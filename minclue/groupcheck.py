import math
def geo_order(m,n):
    N=m*n
    def rows(p): return tuple(p[r]*N+c for r in range(N) for c in range(N))
    def cols(p): return tuple(r*N+p[c] for r in range(N) for c in range(N))
    gens=[]
    for k in range(n):
        for i in range(m-1):
            p=list(range(N)); a=k*m+i; p[a],p[a+1]=p[a+1],p[a]; gens.append(rows(p))
    for k in range(n-1):
        p=list(range(N))
        for i in range(m): p[k*m+i],p[(k+1)*m+i]=p[(k+1)*m+i],p[k*m+i]
        gens.append(rows(p))
    for k in range(m):
        for i in range(n-1):
            p=list(range(N)); a=k*n+i; p[a],p[a+1]=p[a+1],p[a]; gens.append(cols(p))
    for k in range(m-1):
        p=list(range(N))
        for i in range(n): p[k*n+i],p[(k+1)*n+i]=p[(k+1)*n+i],p[k*n+i]
        gens.append(cols(p))
    if m==n: gens.append(tuple(c*N+r for r in range(N) for c in range(N)))
    e=tuple(range(N*N)); seen={e}; frontier=[e]
    while frontier:
        nxt=[]
        for x in frontier:
            for g in gens:
                y=tuple(x[i] for i in g)
                if y not in seen: seen.add(y); nxt.append(y)
        frontier=nxt
    return len(seen)
for (m,n) in [(2,2),(2,3),(3,2),(2,4)]:
    f=math.factorial(m)**n*math.factorial(n)*math.factorial(n)**m*math.factorial(m)*(2 if m==n else 1)
    print(f"m={m} n={n}: cell permutations generated = {geo_order(m,n):,}; formula = {f:,}")
