"""Effective (mod Lambda) sample counts for audit_exact.py. Stdlib only, no floats."""
import runpy, io, contextlib
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    g = runpy.run_path("experiments/R9-V1-audit2/audit_exact.py")
print("audit_exact rerun reproduces saved .out:", buf.getvalue() == open("experiments/R9-V1-audit2/audit_exact.out").read())
cl = lambda b: (b.a % 1, b.b % 1)
B, SM, D = g["BETAS"], g["SMALL"], g["main_data"](g["BASE"])
print("beta raw / classes mod Lambda:", len(B), len({cl(b) for b in B}))
print("small list raw / distinct / classes mod Lambda:", len(SM), len(set(SM)), len({cl(b) for b in SM}))
by = {}
for b, o, e, n, L in D: by.setdefault(cl(b), set()).add((o, e, L))
print("classes with inconsistent (O,E,L):", sum(len(v) > 1 for v in by.values()))
V = [next(iter(v)) for v in by.values()]
print("classes L=0:", sum(L == 0 for o, e, L in V), " L>0:", sum(L > 0 for o, e, L in V))
print("classes with L>0 and equality in (b):", sum(L > 0 and e == 2*L for o, e, L in V))
print("classes with strict inequality in (b):", sum(e < 2*L for o, e, L in V))
b0 = g["B0"]
print("classes met among Lambda, beta0+Lambda, -beta0+Lambda:", len({cl(b) for b in B} & {cl(g["Q"](0)), cl(b0), cl(-b0)}))
print("AUDIT_EFFECTIVE_COMPLETE")
