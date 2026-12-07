import json, sys
N=6
clues=[(0,0,0),(0,3,3),(0,4,4),(1,2,5),(1,4,1),(2,1,2),(2,5,0),(3,0,4),(3,3,1),(4,1,3),(4,3,5),(5,1,0)]
target=[[0,1,2,3,4,5],[3,4,5,0,1,2],[1,2,3,4,5,0],[4,5,0,1,2,3],[2,3,4,5,0,1],[5,0,1,2,3,4]]
alt   =[[0,1,2,3,4,5],[3,4,5,0,1,2],[1,2,3,4,5,0],[4,5,0,1,2,3],[2,3,1,5,0,4],[5,0,4,2,3,1]]
def box(r,c): return (r//2,c//3)
def sees(g,r,c,v):
    """a solved peer of the empty cell (r,c) showing v, as a Lean exclusion term"""
    for j in range(N):
        if j!=c and g.get((r,j))==v: return ('row',f"(row_ne hv h{r}{j})")
    for i in range(N):
        if i!=r and g.get((i,c))==v: return ('col',f"(col_ne hv h{i}{c})")
    for i in range(N):
        for j in range(N):
            if i!=r and j!=c and box(i,j)==box(r,c) and g.get((i,j))==v: return ('box',f"(box_ne hv h{i}{j})")
    return None
def excl(g,cell,v):
    """why `cell` does not hold v: it is filled with something else, or it sees v"""
    if cell in g:
        return None if g[cell]==v else ('filled',f"(filled h{cell[0]}{cell[1]})")
    return sees(g,cell[0],cell[1],v)
def options(g):
    out=[]
    for r in range(N):
        for c in range(N):
            if (r,c) in g: continue
            for v in range(N):
                if sees(g,r,c,v): continue            # v is excluded here
                # hidden single in the box
                br,bc=box(r,c); r2=[i for i in (2*br,2*br+1) if i!=r][0]; cs=[j for j in range(3*bc,3*bc+3) if j!=c]
                cells=[(r,cs[0]),(r,cs[1]),(r2,c),(r2,cs[0]),(r2,cs[1])]
                ex=[excl(g,x,v) for x in cells]
                if all(ex):
                    cost=sum(1 for k,_ in ex if k!='filled')
                    out.append((cost,0,r,c,v,'box',f"box_hidden hv {r2} {cs[0]} {cs[1]} "+" ".join(t for _,t in ex),ex))
                ex=[excl(g,(r,j),v) for j in range(N) if j!=c]
                if all(ex):
                    cost=sum(1 for k,_ in ex if k!='filled')
                    out.append((cost,1,r,c,v,'row',f"row_hidden hv (except{c} "+" ".join(t for _,t in ex)+")",ex))
                ex=[excl(g,(i,c),v) for i in range(N) if i!=r]
                if all(ex):
                    cost=sum(1 for k,_ in ex if k!='filled')
                    out.append((cost,2,r,c,v,'col',f"col_hidden hv (except{r} "+" ".join(t for _,t in ex)+")",ex))
                ex=[sees(g,r,c,w) for w in range(N) if w!=v]
                if all(ex):
                    out.append((5,3,r,c,v,'naked',f"naked (except{v} "+" ".join(t for _,t in ex)+")",ex))
    return sorted(out)
NAMES={'box':'hidden single in its box','row':'hidden single in its row','col':'hidden single in its column','naked':'naked single'}
def chain(g,indent="  "):
    lines=[]; log=[]
    while True:
        o=options(g)
        if not o: break
        cost,_,r,c,v,kind,term,ex=o[0]
        nf=sum(1 for k,_ in ex if k=='filled')
        if kind=='naked': why="the cell sees the other five symbols"
        else: why=f"{nf} of the other cells are filled" + (f", {5-nf} see{'s' if 5-nf==1 else ''} a {v}" if nf<5 else "")
        lines.append(f"{indent}-- r{r}c{c} = {v}: {NAMES[kind]}; {why}")
        lines.append(f"{indent}have h{r}{c} : b.cell {r} {c} = {v} :=")
        lines.append(f"{indent}  {term}")
        g[(r,c)]=v; log.append((r,c,v,kind,cost))
    return lines,log
g=dict(((r,c),v) for r,c,v in clues)
l1,log1=chain(g)
assert all(target[r][c]==v for (r,c),v in g.items())
openc=[(r,c) for r in range(N) for c in range(N) if (r,c) not in g]
print("phase 1:",len(log1),"steps; open:",openc,file=sys.stderr)
from collections import Counter
print("kinds:",Counter(k for *_,k,_ in log1),file=sys.stderr)
print(" ".join(f"r{r}c{c}={v}[{k}/{cost}]" for r,c,v,k,cost in log1),file=sys.stderr)
# Ariadne's thread on the first open cell
r0,c0=openc[0]
cands=[v for v in range(N) if not sees(g,r0,c0,v)]
print("thread cell",(r0,c0),"candidates",cands,file=sys.stderr)
assert cands==sorted({target[r0][c0],alt[r0][c0]})
slots=[]
for u in range(N):
    if u==cands[0]: slots.append("(fun h _ => absurd rfl h)")
    elif u==cands[1]: slots.append("(fun _ h => absurd rfl h)")
    else: slots.append(f"(fun _ _ => {sees(g,r0,c0,u)[1][1:-1]})")
ariadne=f"ariadne (x := b.cell {r0} {c0}) {cands[0]} {cands[1]} (fin6_forall\n      "+"\n      ".join(slots)+")"
branches={}
for v in cands:
    g2=dict(g); g2[(r0,c0)]=v
    l,log=chain(g2,indent="    ")
    assert len(g2)==36
    board=target if all(target[r][c]==x for (r,c),x in g2.items()) else alt
    assert all(board[r][c]==x for (r,c),x in g2.items())
    branches[v]={'lines':l,'board':'targetBoard' if board is target else 'altBoard','log':log}
    print("branch",v,"->",branches[v]['board']," ".join(f"r{r}c{c}={x}[{k}]" for r,c,x,k,_ in log),file=sys.stderr)
json.dump({'l1':l1,'open':openc,'ariadne':ariadne,'cands':cands,'thread':[r0,c0],'branches':{str(k):v for k,v in branches.items()},
           'known':sorted(g.items()),'log1':log1},open('gen.json','w'))
