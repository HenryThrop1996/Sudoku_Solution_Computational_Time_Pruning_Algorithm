import math, re, json
m,n=2,3; N=6
grids=[]; g=[[-1]*N for _ in range(N)]; g[0]=list(range(N))
rowm=[0]*N; colm=[1<<j for j in range(N)]; boxm=[0]*N; rowm[0]=63
for j in range(N): boxm[j//n]|=1<<j
def rec(pos):
    if pos==36: grids.append(tuple(v for row in g for v in row)); return
    r,c=divmod(pos,N); b=(r//m)*m+c//n; used=rowm[r]|colm[c]|boxm[b]
    for v in range(N):
        bit=1<<v
        if used&bit: continue
        g[r][c]=v; rowm[r]|=bit; colm[c]|=bit; boxm[b]|=bit; rec(pos+1); rowm[r]^=bit; colm[c]^=bit; boxm[b]^=bit
rec(N)
index={t:i for i,t in enumerate(grids)}
def norm(t):
    lab=[0]*N
    for j in range(N): lab[t[j]]=j
    return tuple(lab[v] for v in t)
rows=lambda p:[p[r]*N+c for r in range(N) for c in range(N)]
cols=lambda p:[r*N+p[c] for r in range(N) for c in range(N)]
gens=[]
for k in range(n):
    p=list(range(N)); a=k*m; p[a],p[a+1]=p[a+1],p[a]; gens.append(rows(p))
for k in range(n-1):
    p=list(range(N))
    for i in range(m): p[k*m+i],p[(k+1)*m+i]=p[(k+1)*m+i],p[k*m+i]
    gens.append(rows(p))
for k in range(m):
    for i in range(n-1):
        p=list(range(N)); a=k*n+i; p[a],p[a+1]=p[a+1],p[a]; gens.append(cols(p))
p=list(range(N))
for i in range(n): p[i],p[n+i]=p[n+i],p[i]
gens.append(cols(p))
parent=list(range(len(grids)))
def find(x):
    while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
    return x
for i,t in enumerate(grids):
    for q in gens:
        a,b=find(i),find(index[norm(tuple(t[k] for k in q))])
        if a!=b: parent[a]=b
size={}
for i in range(len(grids)): size[find(i)]=size.get(find(i),0)+1
reps=[tuple(int(ch) for ch in line.strip()) for line in open('reps6.txt')]
counts=[int(re.search(r"unique puzzles +(\d+)",l).group(1)) for l in open('k8.out') if l.startswith('grid')]
G=2488320
orb=[size[find(index[r])]*720 for r in reps]
assert sum(orb)==28200960 and len(counts)==49
tot=sum(c*o for c,o in zip(counts,orb))
print("classes:",len(reps)," sum of orbit sizes:",sum(orb))
print("8-clue puzzles on the 49 representatives:",sum(counts)," classes with at least one:",sum(1 for c in counts if c))
print("8-clue puzzles over all 28,200,960 grids:",f"{tot:,}")
print("grids that admit an 8-clue puzzle:",f"{sum(o for c,o in zip(counts,orb) if c):,}", "= %.1f%% of all grids"%(100*sum(o for c,o in zip(counts,orb) if c)/28200960))
print("per class (count, |Aut|):"," ".join(f"{c}/{G//o}" for c,o in zip(counts,orb)))
json.dump({'counts':counts,'orb':orb},open('k8summary.json','w'))
