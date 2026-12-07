import json, textwrap, sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
# usage: build.py <tail.lean> [certificate.json] [output.lean]
d=json.load(open(sys.argv[2] if len(sys.argv)>2 else os.path.join(HERE,'cert.json')))
gen=open(os.path.join(ROOT,'SudokuGeneral.lean')).read()
i=gen.index("structure Board (m n : Nat) where"); j=gen.index("/-! ## 1. Transpositions")
general_defs=gen[i:j].rstrip()
i=gen.index("/-- `p` has exactly one valid completion. -/"); j=gen.index("/-- A bijection of the symbols, given together with its inverse. -/")
hasunique=gen[i:j].rstrip()
i=gen.index("theorem board_ext {m n : Nat}"); j=gen.index("/-! ### One missing row, or one missing column, is forced -/")
board_ext=gen[i:j].rstrip()
def rows(L): return "  [ "+"\n  , ".join(", ".join(map(str,L[9*r:9*r+9])) for r in range(9))+" ]"
cert="\n".join("  "+l for l in textwrap.wrap(d['lean'], 96, break_long_words=False, break_on_hyphens=False))
S=open(os.path.join(HERE,'template.lean')).read()
tail=open(sys.argv[1]).read() if len(sys.argv)>1 else ""
rep={"@@GENERAL_DEFS@@":general_defs,"@@HASUNIQUE@@":hasunique,"@@BOARD_EXT@@":board_ext,"@@CLUES@@":rows(d['puzzle']),"@@SOLUTION@@":rows(d['solution']),"@@CERT@@":cert,"@@STATS@@":d.get('stats','')}
for k,v in rep.items():
    assert S.count(k)==1,k
    S=S.replace(k,v)
S+=tail
open(sys.argv[3] if len(sys.argv)>3 else os.path.join(ROOT,'SudokuCert9.lean'),'w').write(S)
print("written",S.count("\n"),"lines,",len(S),"bytes")
