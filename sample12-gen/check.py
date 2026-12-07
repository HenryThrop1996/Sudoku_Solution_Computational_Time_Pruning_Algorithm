import itertools
N=6
clues=[(0,0,0),(0,3,3),(0,4,4),(1,2,5),(1,4,1),(2,1,2),(2,5,0),(3,0,4),(3,3,1),(4,1,3),(4,3,5),(5,1,0)]
target=[[0,1,2,3,4,5],[3,4,5,0,1,2],[1,2,3,4,5,0],[4,5,0,1,2,3],[2,3,4,5,0,1],[5,0,1,2,3,4]]
cl={(r,c):v for r,c,v in clues}
def valid(G):
    return all(len(set(G[r]))==N for r in range(N)) and all(len({G[r][c] for r in range(N)})==N for c in range(N)) and \
           all(len({G[r][c] for r in (2*B,2*B+1) for c in range(3*S,3*S+3)})==N for B in range(3) for S in range(2))
sols=[]
def rec(G,r):
    if r==N:
        if valid(G): sols.append([row[:] for row in G])
        return
    for perm in itertools.permutations(range(N)):
        if all(perm[c]==v for (rr,c),v in cl.items() if rr==r) and all(perm[c]!=G[i][c] for i in range(r) for c in range(N)):
            G.append(list(perm)); rec(G,r+1); G.pop()
rec([],0)
print("clues:",len(clues),"blanks:",36-len(clues),"| target valid:",valid(target),"| target agrees with clues:",all(target[r][c]==v for r,c,v in clues))
print("number of valid completions:",len(sols),"| target among them:",target in sols)
for s in sols:
    print()
    for r in range(N): print(" ".join(map(str,s[r])),"  ","".join("." if s[r][c]==target[r][c] else "x" for c in range(N)))
