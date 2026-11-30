"""Shared helpers: rational enclosures of e and pi, exact rational arithmetic (category 4 only)."""
from fractions import Fraction as Fr
from math import factorial
def e_enclosure(K=200):
    s = sum(Fr(1, factorial(k)) for k in range(K+1))
    # tail: sum_{k>K} 1/k! < 2/(K+1)!
    return s, s + Fr(2, factorial(K+1))
def _atan_inv(n, terms):
    # alternating series for atan(1/n); returns rigorous [lo, hi]
    s = Fr(0)
    for k in range(terms):
        s += Fr((-1)**k, (2*k+1)*n**(2*k+1))
    nxt = Fr(1, (2*terms+1)*n**(2*terms+1))
    return (s, s+nxt) if terms % 2 == 0 else (s-nxt, s)
def pi_enclosure(terms=400):
    a = _atan_inv(5, terms); b = _atan_inv(239, max(terms//3, 4)*2)
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]   # Machin: pi = 16 atan(1/5) - 4 atan(1/239)
E_LO, E_HI = e_enclosure()
PI_LO, PI_HI = pi_enclosure()
def imul(c, lo, hi):
    return (c*lo, c*hi) if c >= 0 else (c*hi, c*lo)
def abs_lo_hi(lo, hi):
    if lo > 0: return lo, hi
    if hi < 0: return -hi, -lo
    return Fr(0), max(-lo, hi)
if __name__ == "__main__":
    from mpmath import iv, mp
    mp.dps = iv.dps = 50
    print("e width < 1e-100:", E_HI-E_LO < Fr(1, 10**100), " pi width < 1e-100:", PI_HI-PI_LO < Fr(1, 10**100))
    print("2<e<3:", 2 < E_LO and E_HI < 3, " 3<pi<3.15:", 3 < PI_LO and PI_HI < Fr(315, 100))
    e50, p50 = mp.mpf(E_LO.numerator)/E_LO.denominator, mp.mpf(PI_LO.numerator)/PI_LO.denominator
    print("diff to mpmath e, pi (50 digits):", mp.nstr(abs(e50-mp.e), 3), mp.nstr(abs(p50-mp.pi), 3))
