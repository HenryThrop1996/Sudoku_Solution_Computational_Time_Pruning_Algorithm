#!/usr/bin/env python3
"""Regenerate README.md.  The theorem statements are cut verbatim from the Lean sources and the axiom
lists are read from AUDIT.md, so run `tools/audit.py` first.

    python3 tools/build_readme.py
"""
import os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (file, name as Lean prints it, which occurrence of `theorem <short name>` in the file, plain-English meaning)
THEOREMS = [
    ("SudokuNonUnique.lean", "no_unique_completion_le_four", 0, "6×6: a puzzle with at most 4 clues never has a unique solution (exchange two unused symbols)."),
    ("SudokuNonUnique.lean", "empty_band_not_unique", 0, "6×6: a clue-free 2-row band rules out uniqueness (exchange its two rows)."),
    ("SudokuNonUnique.lean", "empty_stack_not_unique", 0, "6×6: a clue-free 3-column stack rules out uniqueness."),
    ("SudokuNonUnique.lean", "patch_valid", 0, "Latin-subsquare trade: relabelling a sub-grid whose rows and columns each hold every symbol of a set keeps the board valid."),
    ("SudokuNonUnique.lean", "cyclic_subsquare_trade", 0, "On a 3×3 cyclic subsquare, two symbols absent from the clues inside it can be exchanged."),
    ("SudokuNonUnique.lean", "unavoidable_3x3_not_unique", 0, "A clue-free 3×3 cyclic subsquare is an unavoidable set."),
    ("SudokuNonUnique.lean", "unavoidable_3x3_one_clue_not_unique", 0, "One clue inside the subsquare is still not enough."),
    ("ScalablePigeonhole.lean", "length_le_of_nodup_of_subset", 0, "Pigeonhole for lists: a duplicate-free list contained in `l` is no longer than `l`."),
    ("ScalablePigeonhole.lean", "Listing.two_missing", 0, "Any alphabet: a list two shorter than the alphabet misses two distinct symbols."),
    ("ScalablePigeonhole.lean", "Listing.surj_of_inj", 0, "Any alphabet: an injective self-map is onto."),
    ("SudokuGeneral.lean", "no_unique_of_two_unused", 0, "All m, n: two symbols that appear in no clue rule out uniqueness."),
    ("SudokuGeneral.lean", "no_unique_of_clue_bound", 0, "All m, n: at most m·n − 2 clues rule out uniqueness."),
    ("SudokuGeneral.lean", "empty_band_not_unique", 0, "All n, m ≥ 2: a clue-free band rules out uniqueness."),
    ("SudokuGeneral.lean", "empty_stack_not_unique", 0, "All m, n ≥ 2: a clue-free stack rules out uniqueness."),
    ("SudokuGeneral.lean", "empty_band_claim_iff", 0, "The condition m ≥ 2 is exactly right: for n > 0 the band statement holds iff 2 ≤ m."),
    ("SudokuGeneral.lean", "empty_stack_claim_iff", 0, "Likewise for stacks: for m > 0 the statement holds iff 2 ≤ n."),
    ("SudokuGeneral.lean", "standardise_top_row", 0, "Relabelling symbols so that the top row reads 0, 1, 2, … preserves uniqueness."),
    ("SudokuGeneral.lean", "solveBlanks_sound", 0, "Solver soundness: every returned board is a valid completion."),
    ("SudokuGeneral.lean", "solveBlanks_complete", 0, "Solver completeness: if the blanks cover every empty cell, every valid completion is returned."),
    ("SudokuGeneral.lean", "hasUniqueCompletion_iff_solveBlanks", 0, "The solver settles uniqueness."),
    ("SudokuGeneral.lean", "solveBlanks_length_le", 0, "Exponential upper bound on answers: at most (m·n)^k boards for k blanks."),
    ("SudokuGeneral.lean", "searchNodes_le", 0, "Exponential upper bound on work: at most (m·n + 1)^k recursive calls."),
    ("SudokuGeneral.lean", "solveBlanks_length_le_searchNodes", 0, "At most one answer per call."),
    ("SudokuSample.lean", "target_valid", 0, "The target board of the 11-clue puzzle is valid."),
    ("SudokuSample.lean", "target_extends", 0, "It extends the 11 clues."),
    ("SudokuSample.lean", "sample_forced", 0, "11-clue puzzle: 16 of the 25 blanks are forced, by last-remaining-candidate deductions."),
    ("SudokuSample.lean", "sample_not_unique", 0, "11-clue puzzle: the supplied uniqueness claim is false."),
    ("SudokuSample.lean", "open_cells_not_forced", 0, "11-clue puzzle: none of the other 9 blanks is forced."),
    ("SudokuSample.lean", "repaired_unique", 0, "11 clues plus r4c2 = 4: unique, by deduction."),
    ("SudokuSample12.lean", "sample_forced", 0, "12-clue puzzle: 20 of the 24 blanks are forced, by hidden singles."),
    ("SudokuSample12.lean", "sample_two_solutions", 0, "12-clue puzzle: exactly two completions, by one Ariadne's-thread case split."),
    ("SudokuSample12.lean", "sample_not_unique", 0, "12-clue puzzle: the supplied uniqueness claim is false."),
    ("SudokuSample12.lean", "repaired_unique", 0, "13 clues: unique."),
    ("SudokuCert9.lean", "checkUnique_sound", 0, "Certificate checker soundness: an accepted certificate proves validity, extension and uniqueness."),
    ("SudokuCert9.lean", "hard9x9_check", 0, "The checker accepts the 2,932-step certificate (kernel evaluation)."),
    ("SudokuCert9.lean", "hard9x9_unique", 0, "The 21-clue 9×9 puzzle has exactly one valid completion."),
]


def statement(src, name):
    short = name.split(".")[-1]
    hits = [m.start() for m in re.finditer(r"^theorem " + re.escape(short) + r"\b", src, re.M)]
    if not hits:
        raise SystemExit("theorem not found: " + name)
    start = hits[0]
    # the statement ends where the proof starts
    ends = [m.start() for m in re.finditer(r" :=( by)?\s*$|^  \| ", src[start:], re.M)]
    text = src[start:start + ends[0]].rstrip()
    return re.sub(r"^theorem " + re.escape(short), "theorem " + name, text)


def axioms(audit):
    out = {}; current = None
    for line in audit.splitlines():
        m = re.match(r"### `(.*)`", line)
        if m: current = m.group(1)
        m = re.match(r"'(.*)' depends on axioms: \[(.*)\]", line)
        if m and current: out[(current, m.group(1))] = m.group(2)
        m = re.match(r"'(.*)' does not depend on any axioms", line)
        if m and current: out[(current, m.group(1))] = "none"
    return out


def main():
    audit = open(os.path.join(ROOT, "AUDIT.md"), encoding="utf8").read()
    ax = axioms(audit)
    version = re.search(r"Toolchain: `(.*)`", audit).group(1)
    passed = "**PASS**" in audit
    srcs = {}
    rows, exact = [], []
    lastfile = None
    for f, name, _, meaning in THEOREMS:
        srcs.setdefault(f, open(os.path.join(ROOT, f), encoding="utf8").read())
        a = ax.get((f, name))
        if a is None:
            raise SystemExit(f"no axiom record for {f}:{name}; add it to tools/audit.py and rerun the audit")
        rows.append(f"| `{name}` | `{f}` | {meaning} | {a} |")
        if f != lastfile:
            exact.append(f"\n#### `{f}`\n"); lastfile = f
        exact.append("```lean\n" + statement(srcs[f], name) + "\n```\n")
    t = open(os.path.join(ROOT, "tools", "README.template.md"), encoding="utf8").read()
    t = t.replace("@@THEOREM_TABLE@@", "\n".join(rows)).replace("@@EXACT@@", "\n".join(exact).strip())
    t = t.replace("@@TOOLCHAIN@@", version).replace("@@AUDIT_RESULT@@", "PASS" if passed else "FAIL")
    assert "@@" not in t
    open(os.path.join(ROOT, "README.md"), "w", encoding="utf8").write(t)
    print("README.md written:", len(rows), "theorems")


if __name__ == "__main__":
    main()
