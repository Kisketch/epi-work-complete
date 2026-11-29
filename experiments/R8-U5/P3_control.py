"""Positive control: for tau=578/1000 > 1/sqrt3 the window system at a=2 must stay feasible (U4(a) is a genuine solution).
The generator must therefore report UNDECIDED there; a 'proof' would expose a soundness bug."""
from fractions import Fraction as F
from P3_gen import Gen
assert 3*578**2>1000**2
for maxd in (6,10,14):
    g=Gen(2,F(578,1000),20,20,maxd); g.rec([],[],False,False)
    print("tau=578/1000 a=2 maxdepth",maxd,"undecided",len(g.fail),"first:",[ [l for l,_ in x] if not isinstance(x,bool) else x for x in g.fail[0]] if g.fail else None)
    assert g.fail
print("P3-CONTROL-COMPLETE: feasible as required")
