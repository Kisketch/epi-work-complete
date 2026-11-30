"""Audit, item 7 reverse proof: phi=e^z-1-z on |z|=2. Grid + Lipschitz bound.
Needs: min_{|z|=2}|phi| > theta = e^r-1-r (r=1.01), and winding number 2 (only the
double zero at 0). Then each w with |w|<=theta has exactly 2 preimages in |z|<2, so
h = h0(phi)+z h1(phi) with h0,h1 holomorphic near |w|<=theta.
Floating point with a 1e-9 slack (far above rounding), not interval arithmetic."""
import cmath, math
def check(f, fp_bound, R, n=200000):
    step = 2*math.pi*R/n; mn = 1e9; w = 0.0
    prev = f(R+0j); mx = 0.0
    for k in range(1, n+1):
        v = f(R*cmath.exp(2j*math.pi*k/n)); mn = min(mn, abs(v))
        da = cmath.phase(v/prev); w += da; mx = max(mx, abs(da)); prev = v
    return mn-fp_bound*step-1e-9, round(w/(2*math.pi)), mx
th = math.exp(1.01)-2.01
low, wn, mx = check(lambda z: cmath.exp(z)-1-z, math.exp(2)+1, 2.0)
print(f"theta={th:.6f}; lower bound min_|z|=2 |phi| = {low:.6f}; winding={wn}; max step angle={mx:.2e}; PASS={low>th and wn==2}")
low, wn, mx = check(lambda z: cmath.exp(z)-1-z, math.exp(9)+1, 9.0)
print(f"control R=9 (encloses the next zeros near 2.09+-7.46i): winding={wn}; PASS={wn==2} (must be False)")
low, wn, mx = check(lambda z: cmath.exp(z)-1-z, math.exp(1.2)+1, 1.2)
print(f"control R=1.2: lower bound={low:.6f}; PASS={low>th and wn==2} (must be False)")
