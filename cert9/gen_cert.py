#!/usr/bin/env python3
"""Build a uniqueness certificate for a 9x9 Sudoku: a tree of forced single deductions, case splits on a
cell's legal candidates, and local row/column/box contradictions.  The tree is found by search (untrusted);
`check` below re-implements the Lean checker so the certificate is validated before it is written out."""
import sys, random
sys.setrecursionlimit(100000)
SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
ORDER = list(range(81))
if SEED: random.Random(SEED).shuffle(ORDER)       # scan order for forced deductions; seed 0 = row by row
PUZ = "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4.."
N = 81
def peer(i, j):
    return i != j and (i // 9 == j // 9 or i % 9 == j % 9 or (i // 27 == j // 27 and (i % 9) // 3 == (j % 9) // 3))
PEERS = [[j for j in range(N) if peer(i, j)] for i in range(N)]
clue = [0 if ch == '.' else int(ch) for ch in PUZ]          # 0 = blank, 1..9 = symbol
def cands(st, i):
    seen = {st[j] for j in PEERS[i]}
    return [v for v in range(1, 10) if v not in seen]

# ---- plain solver, to get the solution and confirm it is the only one
def solve_all(st, out, limit=2):
    best = None
    for i in range(N):
        if st[i] == 0:
            c = cands(st, i)
            if not c: return
            if best is None or len(c) < len(best[1]): best = (i, c)
    if best is None: out.append(st[:]); return
    i, c = best
    for v in c:
        st[i] = v; solve_all(st, out, limit); st[i] = 0
        if len(out) >= limit: return
sols = []; solve_all(clue[:], sols)
assert len(sols) == 1, len(sols)
SOL = sols[0]

# ---- certificate search
def witnesses(st, i, values, prefer):
    """for each excluded value, one filled peer showing it; returns the non-clue cells used"""
    used = set()
    for w in values:
        js = [j for j in PEERS[i] if st[j] == w]
        assert js, (i, w)
        free = [j for j in js if clue[j]]
        if free: continue
        again = [j for j in js if j in prefer or j in used]
        used.add(again[0] if again else js[0])
    return used
def propagate_probe(st, i, v):
    """place v at i and follow forced singles; returns (dead, steps)"""
    st = st[:]; st[i] = v; steps = 0
    while True:
        move = None
        for j in range(N):
            if st[j] == 0:
                c = cands(st, j)
                if not c: return True, steps
                if len(c) == 1 and move is None: move = (j, c[0])
        if move is None: return False, steps
        st[move[0]] = move[1]; steps += 1
def choose_split(st):
    best = None
    for i in ORDER:
        if st[i]: continue
        c = cands(st, i)
        if len(c) > 3: continue
        res = [propagate_probe(st, i, v) for v in c]
        dead = sum(1 for d, _ in res if d)
        key = (len(c) - dead, sum(s for d, s in res if d), len(c), -sum(s for d, s in res if not d))
        if best is None or key < best[0]: best = (key, i, c)
    if best is None:                                   # no cell with <= 3 candidates: take the fewest
        i = min((j for j in range(N) if st[j] == 0), key=lambda j: len(cands(st, j)))
        return i, cands(st, i)
    return best[1], best[2]
def prove(st):
    """returns (cert, support); support is None when the subtree reaches the solution, otherwise the set of
    non-clue cells that must already be filled for the refutation below to go through"""
    single = None
    for i in ORDER:
        if st[i] == 0:
            c = cands(st, i)
            if not c: return ('contra', i), witnesses(st, i, range(1, 10), set())
            if len(c) == 1 and single is None: single = (i, c[0])
    if all(st): 
        assert st == SOL; return ('solved',), None
    if single:
        i, v = single
        st2 = st[:]; st2[i] = v
        sub, sup = prove(st2)
        if sup is not None and i not in sup: return sub, sup            # the deduction was not needed
        w = witnesses(st, i, [x for x in range(1, 10) if x != v], sup or set())
        return ('forced', i, v, sub), (None if sup is None else (sup - {i}) | w)
    i, c = choose_split(st)
    subs = []; total = set(); solved = False
    for v in c:
        st2 = st[:]; st2[i] = v
        sub, sup = prove(st2)
        if sup is not None and i not in sup: return sub, sup            # this case refutes the state by itself
        subs.append((v, sub))
        if sup is None: solved = True
        else: total |= sup - {i}
    w = witnesses(st, i, [x for x in range(1, 10) if x not in c], total)
    return ('split', i, subs), (None if solved else total | w)

# ---- a re-implementation of the acceptance conditions of the Lean checker `checkCert`, on a plain list of
#      cells (0 = blank, symbol + 1 otherwise) instead of Lean's bit sets
def seen_by(cells, i, v):
    return any(cells[j] == v + 1 and j != i and peer(i, j) for j in range(N))
def excluded_range(cells, i, lo, hi):
    return all(seen_by(cells, i, w) for w in range(lo, hi))
stats = {'nodes': 0, 'scans': 0}
def check(cells, mode, cert):
    stats['nodes'] += 1
    k = cert[0]
    if mode is None:
        if k == 'solved': return cells == [x for x in SOL]
        if k == 'contra': return cert[1] < 81 and cells[cert[1]] == 0 and excluded_range(cells, cert[1], 0, 9)
        if k == 'forced':
            _, i, v, rest = cert
            if not (i < 81 and v < 9 and cells[i] == 0 and excluded_range(cells, i, 0, v) and excluded_range(cells, i, v + 1, 9)): return False
            c2 = cells[:]; c2[i] = v + 1
            return check(c2, None, rest)
        if k == 'split': return cert[1] < 81 and cells[cert[1]] == 0 and check(cells, (cert[1], 0), cert[2])
        return False
    i, lo = mode
    if k == 'case':
        _, v, sub, others = cert
        if not (lo <= v and v < 9 and excluded_range(cells, i, lo, v)): return False
        c2 = cells[:]; c2[i] = v + 1
        return check(c2, None, sub) and check(cells, (i, v + 1), others)
    if k == 'end': return excluded_range(cells, i, lo, 9)
    return False
def to_checker_form(c):
    """generator trees use symbols 1..9 and n-ary splits; the Lean type uses 0..8 and a chain of cases"""
    k = c[0]
    if k == 'solved': return ('solved',)
    if k == 'contra': return ('contra', c[1])
    if k == 'forced': return ('forced', c[1], c[2] - 1, to_checker_form(c[3]))
    chain = ('end',)
    for v, sub in reversed(c[2]): chain = ('case', v - 1, to_checker_form(sub), chain)
    return ('split', c[1], chain)
def size(c):
    k = c[0]
    if k in ('solved', 'contra', 'end'): return 1
    if k == 'forced': return 1 + size(c[3])
    if k == 'split': return 1 + size(c[2])
    return 1 + size(c[2]) + size(c[3])
def count(c, kind):
    k = c[0]; n = 1 if k == kind else 0
    if k == 'forced': n += count(c[3], kind)
    elif k == 'split': n += count(c[2], kind)
    elif k == 'case': n += count(c[2], kind) + count(c[3], kind)
    return n
def depth(c):
    k = c[0]
    if k == 'forced': return 1 + depth(c[3])
    if k == 'split': return 1 + depth(c[2])
    if k == 'case': return 1 + max(depth(c[2]), depth(c[3]))
    return 1
def lean(c):
    k = c[0]
    if k == 'solved': return ".solved"
    if k == 'contra': return f"(.contradiction {c[1]})"
    if k == 'forced': return f"(.forced {c[1]} {c[2]} {lean(c[3])})"
    if k == 'split': return f"(.caseSplit {c[1]} {lean(c[2])})"
    if k == 'case': return f"(.alt {c[1]} {lean(c[2])} {lean(c[3])})"
    return ".noMoreAlts"
if __name__ == '__main__':
    tree, sup = prove(clue[:])
    assert sup is None
    cert = to_checker_form(tree)
    ok = check(clue[:], None, cert)
    print("checker accepts:", ok, file=sys.stderr)
    assert ok
    print("constructors:", size(cert), {k: count(cert, k) for k in ('forced', 'split', 'case', 'contra', 'end', 'solved')},
          "depth:", depth(cert), "checker calls:", stats['nodes'], file=sys.stderr)
    out = {'puzzle': clue, 'solution': SOL, 'lean': lean(cert),
           'stats': f"{size(cert):,} constructors ({count(cert,'forced'):,} forced deductions, {count(cert,'split'):,} case splits, "
                    f"{count(cert,'contra'):,} contradictions), depth {depth(cert)}"}
    import json; json.dump(out, open(sys.argv[2] if len(sys.argv) > 2 else 'cert.json', 'w'))
    print('SIZE', size(cert), SEED)
    print("lean term length:", len(out['lean']), "characters", file=sys.stderr)
