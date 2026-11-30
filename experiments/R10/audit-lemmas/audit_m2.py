# Material 2 (R10-A): integrality, remainder bound, threshold. Category 4 only.
from fractions import Fraction as Fr
from math import factorial, gcd, log
from functools import reduce
from mpmath import iv, mp
iv.dps = 40
def lcm(a, b): return a*b//gcd(a, b)
def e_enc(K=80):
    s = sum(Fr(1, factorial(i)) for i in range(K+1)); return s, s+Fr(2, factorial(K+1))
elo, ehi = e_enc()

def kernel(rows, n):                       # one nonzero rational kernel vector
    A = [r[:] for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; x = A[r][c]; A[r] = [t/x for t in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                t = A[i][c]; A[i] = [u-t*w for u, w in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == len(A): break
    free = [c for c in range(n) if c not in piv]
    v = [Fr(0)]*n; v[free[0]] = Fr(1)
    for i, c in enumerate(piv): v[c] = -A[i][free[0]]
    return v

def build(z0, dP, dQ, dS, G):
    """integer P,Q,S with P+Q e^{beta z}+S G = O(z^M), M = dP+dQ+dS+2 (G given as list of Fractions)"""
    beta = 1/z0; M = dP+dQ+dS+2
    E = [beta**k/factorial(k) for k in range(M+60)]
    rows = []
    for k in range(dP+1, M):
        rows.append([E[k-j] if k >= j else Fr(0) for j in range(dQ+1)] +
                    [G[k-j] if k >= j else Fr(0) for j in range(dS+1)])
    v = kernel(rows, dQ+dS+2)
    Q, S = v[:dQ+1], v[dQ+1:]
    q = lambda k: sum(Q[j]*E[k-j] for j in range(min(dQ, k)+1))
    s = lambda k: sum(S[j]*G[k-j] for j in range(min(dS, k)+1))
    P = [-(q(k)+s(k)) for k in range(dP+1)]
    den = reduce(lcm, [x.denominator for x in P+Q+S], 1)
    P, Q, S = ([int(x*den) for x in w] for w in (P, Q, S))
    for k in range(M):                     # exact re-check of the vanishing order
        c = (P[k] if k <= dP else 0) + sum(Q[j]*E[k-j] for j in range(min(dQ,k)+1)) \
            + sum(S[j]*G[k-j] for j in range(min(dS,k)+1))
        assert c == 0
    return P, Q, S, M, E

Glog = [Fr(0)]+[Fr(1, k) for k in range(1, 200)]       # -log(1-z)
tot = intok = idok = bndok = 0; negD = negL = negB = skipped = appl = negd = negT = 0
for z0 in (Fr(1), Fr(2, 3), Fr(-3, 2), Fr(1, 5), Fr(-1, 4)):
    b = z0.denominator
    for dP in range(0, 5):
        for dQ in range(0, 5):
            for dS in range(0, 5):
                P, Q, S, M, E = build(z0, dP, dQ, dS, Glog)
                if not any(Q): skipped += 1; continue
                d = max(j for j in range(dQ+1) if Q[j]); Q = Q[:d+1]
                q = [sum(Q[j]*E[k-j] for j in range(min(d, k)+1)) for k in range(M+55)]
                D = reduce(lcm, [Glog[k].denominator for k in range(M)], 1)
                Dm = reduce(lcm, [Glog[k].denominator for k in range(M-1)], 1)
                L = max(d, M-1); Qz = sum(Q[j]*z0**j for j in range(d+1))
                T = sum(q[k]*z0**k for k in range(M))
                X = D*b**L*Qz; Y = -D*b**L*T
                tot += 1
                intok += X.denominator == 1 and Y.denominator == 1
                negD += (Dm*b**L*T).denominator != 1 or any((Dm*q[k]).denominator != 1 for k in range(M))
                negL += L >= 1 and (D*b**(L-1)*T).denominator != 1
                if d >= 1 and b > 1:
                    appl += 1
                    negd += (D*Fr(b)**(d-1)*Qz).denominator != 1 or (D*Fr(b)**(d-1)*T).denominator != 1
                # tail identity, with rigorous truncation error for k>=M+55
                K = M+55; nQ = max(map(abs, Q)); w = max(Fr(1), abs(z0))**d
                tail = D*b**L*sum(q[k]*z0**k for k in range(M, K))
                err = D*b**L*nQ*(d+1)*w*Fr(3, factorial(K-d))
                lo, hi = sorted((X*elo+Y, X*ehi+Y))
                idok += lo-err <= tail <= hi+err
                tail2 = tail - D*b**L*q[M]*z0**M
                negT += not (lo-err <= tail2 <= hi+err)
                if M > d:
                    EE = D*b**L*nQ*(d+1)*w
                    bd = elo*EE/factorial(M-d)
                    bndok += abs(X) <= EE and max(abs(lo), abs(hi)) <= bd
                    negB += max(abs(lo), abs(hi)) > Fr(EE, 1)/factorial(M-d+2)/100
                else: bndok += 1
print("forms:", tot, "(Q=0 skipped:", skipped, ")")
print("X,Y integral:", intok, "| tail identity:", idok, "| |X|<=E and |Xe+Y|<=eE/(M-d)!:", bndok)
print("NEG D_{M-2} instead of D_{M-1} detected:", negD, "| NEG b^(L-1) (T only) detected:", negL, "(0 = control has no power here)",
      "| NEG b^(d-1) detected:", negd, "of", appl, "| NEG tail from k=M+1 detected:", negT,
      "| NEG bound E/(100(M-d+2)!) violated:", negB)

# Step 4: log m! >= cN/2 whenever m>=cN/log N, for c>=e, N>=2 (hand proof in report); interval check on a grid
def lgfac_iv(m):
    s = iv.mpf(0)
    for i in range(2, m+1): s += iv.log(i)
    return s
def grid(c):
    bad = 0; n = 0
    for N in list(range(2, 200))+[500, 1000, 3000]:
        x = c*N/iv.log(N); m = int(mp.ceil(x.b)); n += 1
        if not (lgfac_iv(m).a >= (c*N/2).b): bad += 1
    return bad, n
for nm, c in (("e", iv.exp(iv.mpf(1))), ("5", iv.mpf(5)), ("NEG 1/10", iv.mpf(1)/10)):
    print("step4 c=%s: failures/grid =" % nm, grid(c))

# Boundary test: Pade of e^z at z0=1 (S=0). Q(1)!=0 although M-d=d+1; needs N ~ log||Q||.
print("Pade boundary test (S=0, z0=1, Gamma=e, K=2): n, log||Q||, N, (M-d)logN/N, Q(1)!=0")
for n in (5, 10, 20, 40, 80, 160, 320):
    Qp = [(-1)**j*factorial(2*n-j)//(factorial(j)*factorial(n-j)) for j in range(n+1)]
    g = reduce(gcd, Qp); Qp = [x//g for x in Qp]
    P = [abs(x) for x in Qp]
    E = [Fr(1, factorial(k)) for k in range(2*n+2)]
    if n <= 40:
        assert all((P[k] if k <= n else 0)-sum(Qp[j]*E[k-j] for j in range(min(n,k)+1)) == 0 for k in range(2*n+1))
    lq = float(mp.log(max(map(abs, Qp)))); M = 2*n+1
    N = max(int(lq)+1, n+1)                 # M <= 2N and d <= 2N
    print("  ", n, round(lq, 2), N, round((M-n)*log(N)/N, 4), sum(Qp) != 0)
