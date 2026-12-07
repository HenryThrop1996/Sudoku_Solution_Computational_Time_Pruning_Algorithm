import sys, math, itertools, json
def run(m,n):
    N=m*n
    # all grids with first row 0..N-1 (a transversal of the relabelling orbits)
    grids=[]
    g=[[-1]*N for _ in range(N)]; g[0]=list(range(N))
    rowm=[0]*N; colm=[1<<j for j in range(N)]; boxm=[0]*(N)   # box index = (r//m)*m + c//n
    rowm[0]=(1<<N)-1
    for j in range(N): boxm[(0//m)*m + j//n] |= 1<<j
    def rec(pos):
        if pos==N*N: grids.append(tuple(v for row in g for v in row)); return
        r,c=divmod(pos,N); b=(r//m)*m+c//n
        used=rowm[r]|colm[c]|boxm[b]
        for v in range(N):
            bit=1<<v
            if used&bit: continue
            g[r][c]=v; rowm[r]|=bit; colm[c]|=bit; boxm[b]|=bit
            rec(pos+1)
            rowm[r]^=bit; colm[c]^=bit; boxm[b]^=bit
    rec(N)
    index={t:i for i,t in enumerate(grids)}
    def norm(t):
        lab=[0]*N
        for j in range(N): lab[t[j]]=j
        return tuple(lab[v] for v in t)
    def perm_rows(p): return [p[r]*N+c for r in range(N) for c in range(N)]
    def perm_cols(p): return [r*N+p[c] for r in range(N) for c in range(N)]
    gens=[]
    for k in range(n):               # swap adjacent rows inside band k
        for i in range(m-1):
            p=list(range(N)); a=k*m+i; p[a],p[a+1]=p[a+1],p[a]; gens.append(perm_rows(p))
    for k in range(n-1):             # swap adjacent bands
        p=list(range(N))
        for i in range(m): p[k*m+i],p[(k+1)*m+i]=p[(k+1)*m+i],p[k*m+i]
        gens.append(perm_rows(p))
    for k in range(m):               # swap adjacent columns inside stack k
        for i in range(n-1):
            p=list(range(N)); a=k*n+i; p[a],p[a+1]=p[a+1],p[a]; gens.append(perm_cols(p))
    for k in range(m-1):             # swap adjacent stacks
        p=list(range(N))
        for i in range(n): p[k*n+i],p[(k+1)*n+i]=p[(k+1)*n+i],p[k*n+i]
        gens.append(perm_cols(p))
    if m==n: gens.append([c*N+r for r in range(N) for c in range(N)])   # transpose
    parent=list(range(len(grids)))
    def find(x):
        while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
        return x
    for i,t in enumerate(grids):
        for p in gens:
            j=index[norm(tuple(t[q] for q in p))]
            a,b=find(i),find(j)
            if a!=b: parent[a]=b
    comps={}
    for i in range(len(grids)): comps.setdefault(find(i),[]).append(i)
    G=math.factorial(N)*math.factorial(m)**n*math.factorial(n)*math.factorial(n)**m*math.factorial(m)*(2 if m==n else 1)
    total=len(grids)*math.factorial(N)
    auts=sorted(G//(len(c)*math.factorial(N)) for c in comps.values())
    assert all(G%(len(c)*math.factorial(N))==0 for c in comps.values())
    print(f"m={m} n={n} side={N}: grids={total:,}  |G|={G:,}  classes={len(comps)}  grids/classes={total/len(comps):,.1f}  "
          f"(= {total/len(comps)/G:.4f} of |G|)  classes with trivial automorphism group: {sum(1 for a in auts if a==1)}  largest |Aut|={auts[-1]}")
    reps=[min(grids[i] for i in c) for c in comps.values()]
    return sorted(reps), auts
out={}
for (m,n) in [(2,2),(2,3),(3,2)]:
    reps,auts=run(m,n)
    out[f"{m}x{n}"]={'reps':["".join(map(str,t)) for t in reps],'auts':auts}
json.dump(out,open('classes.json','w'))
G=lambda m,n: math.factorial(m*n)*math.factorial(m)**n*math.factorial(n)*math.factorial(n)**m*math.factorial(m)*(2 if m==n else 1)
print()
for (m,n) in [(2,2),(2,3),(2,4),(3,3),(2,5),(3,4),(4,4)]:
    geo=G(m,n)//math.factorial(m*n)
    print(f"m={m} n={n} side={m*n:2d}: geometric={geo:,}  relabel={math.factorial(m*n):,}  |G|={G(m,n):,}")
g9=6670903752021072936960; c9=5472730538
print(f"\n9x9 (literature values): grids={g9:,} classes={c9:,} grids/classes={g9/c9:,.0f} = {g9/c9/G(3,3):.6f} of |G|={G(3,3):,}")
print("C(81,16)=",f"{math.comb(81,16):,}","C(81,17)=",f"{math.comb(81,17):,}","C(36,7)=",f"{math.comb(36,7):,}","C(36,8)=",f"{math.comb(36,8):,}","C(16,3)=",math.comb(16,3))
print("naive 9x9 pairs: %.3e ; after symmetry: %.3e"%(g9*math.comb(81,16), c9*math.comb(81,16)))
