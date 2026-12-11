import sys,os,json,subprocess,tempfile; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lib import *
# (a claim that the reader does not read would break the numbering of an article's proofs: it is left out here
# and listed; gen.py should have none)
d=json.load(open(OUT+'bZ5.json')); keep=[]; bad=[]
pre='\\documentclass{article}\n\\usepackage{amsmath,amssymb,amsthm}\n\\usepackage[vocab=types]{leanify}\n\\newtheorem{lemma}{Lemma}\n\\begin{document}\n\\begin{lemma}\\label{a}\n'
for c in d['claims']:
    f=tempfile.NamedTemporaryFile('w',suffix='.tex',delete=False); f.write(pre+c[1]+'\n\\end{lemma}\n\\end{document}\n'); f.close()
    r=subprocess.run([R+'.lake/build/bin/leanify','check',f.name,'--vocab','types','--claims'],capture_output=True,text=True,cwd=R)
    os.unlink(f.name)
    o=r.stdout+r.stderr
    if 'info: claim 0' in o and 'info: claim 1' not in o and 'not checked' not in o and 'partly checked' not in o and 'cannot read' not in o: keep.append(c)
    else: bad.append(c[0])
print('claims read:',len(keep),'not read:',bad)
d['claims']=keep; json.dump(d,open(OUT+'bZ5.json','w',newline='\n'))
articles('bZ5','GapDeviceZ','Rows said through a device, batch Z','Category theory rows of the ledger (wave 2 of full Mathlib support, 2026-12-09, after checkpoint 4) said through the categories and functors of batch U: properties of a functor (creating finite coproducts, reflecting finite products and coproducts, reflecting effective epimorphisms, finite effective epimorphic families, projective and injective objects), isomorphisms of categories and exponential ideals, preserving biproducts, pointwise Kan extensions at an object, and the tensor functors of a monoidal category.',n=18,start=17)
