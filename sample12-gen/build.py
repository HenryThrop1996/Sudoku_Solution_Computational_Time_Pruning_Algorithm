import json, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
d=json.load(open(os.path.join(HERE,'gen.json')))
gen=open(os.path.join(ROOT,'SudokuGeneral.lean')).read()
old=open(os.path.join(ROOT,'SudokuSample.lean')).read()
i=gen.index("structure Board (m n : Nat) where"); j=gen.index("/-! ## 1. Transpositions")
general_defs=gen[i:j].rstrip()+"\n"
i=gen.index("/-! ## 2. Pigeonhole for lists"); j=gen.index("/-! ## 3. Three symmetries")
pigeon=gen[i:j].rstrip()+"\n"
pigeon=pigeon.replace("/-! ## 2. Pigeonhole for lists (no case split on the alphabet) -/","/-! ## 2. Every row and column shows every symbol (from `SudokuGeneral.lean`, verbatim) -/")
assert "verbatim" in pigeon
i=old.index("/-! ## 1. Six indices -/"); j=old.index("/-! ## 4. The target is a valid completion -/")
common=old[i:j].rstrip()+"\n"
common=common.replace("## 2. Checking a completed grid","## 3. Checking a completed grid").replace("## 3. Puzzles as clue lists","## 4. Puzzles as clue lists")
clues=[(0,0,0),(0,3,3),(0,4,4),(1,2,5),(1,4,1),(2,1,2),(2,5,0),(3,0,4),(3,3,1),(4,1,3),(4,3,5),(5,1,0)]
target=[[0,1,2,3,4,5],[3,4,5,0,1,2],[1,2,3,4,5,0],[4,5,0,1,2,3],[2,3,4,5,0,1],[5,0,1,2,3,4]]
clue_haves="\n".join(f"  have h{r}{c} : b.cell {r} {c} = {v} := ha (clue {r} {c} {v}) (by simp [sampleClues])" for r,c,v in clues)
open_cells=[tuple(x) for x in d['open']]
open_list=", ".join(f"({r}, {c})" for r,c in open_cells)
forced=[(r,c) for r in range(6) for c in range(6) if (r,c) not in open_cells]
extract="\n".join(f"  have h{r}{c} : b.cell {r} {c} = {target[r][c]} := hF {r} {c} (by simp [openCells])" for r,c in forced)
exc=[]
for k in range(6):
    hyps=" ".join(f"(h{w} : P {w})" for w in range(6) if w!=k)
    args=" ".join("(fun h => absurd rfl h)" if w==k else f"(fun _ => h{w})" for w in range(6))
    exc.append(f"theorem except{k} {{P : Fin 6 → Prop}} {hyps} : ∀ x, x ≠ {k} → P x :=\n  fin6_forall {args}")
exc="\n\n".join(exc)
r0,c0=d['thread']; v1,v2=d['cands']
S=open(os.path.join(HERE,'template.lean')).read()
rep={"@@GENERAL_DEFS@@":general_defs,"@@PIGEON@@":pigeon,"@@COMMON@@":common,"@@CLUE_HAVES@@":clue_haves,"@@CHAIN1@@":"\n".join(d['l1']),
     "@@OPEN@@":open_list,"@@EXTRACT@@":extract,"@@EXCEPT@@":exc,"@@ARIADNE@@":d['ariadne'],
     "@@BRANCH_A@@":"\n".join(d['branches'][str(v1)]['lines']),"@@BRANCH_B@@":"\n".join(d['branches'][str(v2)]['lines']),
     "@@THREAD@@":f"h{r0}{c0}","@@V1@@":str(v1),"@@V2@@":str(v2),"@@TR@@":str(r0),"@@TC@@":str(c0)}
assert d['branches'][str(v1)]['board']=='altBoard' and d['branches'][str(v2)]['board']=='targetBoard'
for k,v in rep.items(): S=S.replace(k,v)
assert "@@" not in S, S[S.index("@@"):S.index("@@")+40]
open(os.path.join(ROOT,'SudokuSample12.lean'),'w').write(S)
print("written", S.count("\n"), "lines")
