import re, glob, statistics, sys
def parse(line):
    d={}
    d['tag']=line.split()[0]
    for k in ['N','clues','blanks','sols','nodes','branch','dead','t_first','t_total','nodes/s','blanks/s']:
        m=re.search(re.escape(k)+r"=\s*([-+]?[0-9.]+(?:e[-+]?[0-9]+)?)(\+CAP)?",line)
        if m: d[k]=float(m.group(1)); 
        if k=='sols' and m: d['cap']=bool(m.group(2))
    return d
for f in sorted(glob.glob('results/n*_s*.txt'), key=lambda x:(int(re.search(r'n(\d+)_',x).group(1)),x)):
    print("==",f)
    rows=[l for l in open(f)]
    for l in rows:
        if l.startswith(('verify','gen-','one-pass')): print("  ",l.strip()[:200])
    for l in rows:
        if l.startswith(('forced','sparse')):
            d=parse(l); print(f"   {d['tag']:7s} clues={int(d['clues'])} blanks={int(d['blanks'])} sols={int(d['sols'])}{'+CAP' if d['cap'] else ''} nodes={int(d['nodes'])} branch={int(d['branch'])} t_total={d['t_total']:.3e}s nodes/s={d['nodes/s']:.3e}")
    dens={}
    for l in rows:
        if l.startswith('dens'):
            d=parse(l); dens.setdefault(d['tag'],[]).append(d)
    for tag,L in dens.items():
        out=[]
        for d in L:
            s="CAP" if d['cap'] else ("unique" if d['sols']==1 else "multi")
            out.append(f"{s}:{int(d['nodes'])}n/{d['t_total']:.2e}s")
        print(f"   {tag} clues={int(L[0]['clues'])}: "+"  ".join(out))
