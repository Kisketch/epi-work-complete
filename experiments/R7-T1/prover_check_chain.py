"""R7-T1 prover side check (category 4 evidence only; NOT a proof step).
Exact integer/Fraction arithmetic.  For every tested word W (K>=2) and every
r != 0 mod K, checks the identities of proofs/R7-T1.md:
  (defect) K | w_j X_j + X_{j-1} - X_{j+1};  some n_j != 0;
  (E1) c_i X_{i+1} = c_{i+1} X_i - K c_i n_i     (i = first nonzero defect)
  (E0) if i = l: z_l = n_l
  (E2) if i < l: z_i = (1+a b) n_i + b z_{i+1}
  (E7id) if i < l, w_{i+1}=1, n_i=1 (after sign change):
       X_{i+2}/(c_{i+2}c'_{i+1}) = z_{i+1} - (n_{i+1}-a)(1+alpha*beta)
  and that T = beta*z_{i+2} (i+2<=l) or T = beta = 0 (i+1=l);
  (conclusion) v(r) > 2/3 strictly.
v(r) is computed directly from the S.1 definition.
"""
import itertools, time
from fractions import Fraction as F

def cont(w):
    p, q = 0, 1
    for x in w:
        p, q = q, x * q + p
    return q

def check(W):
    l = len(W); K = cont(W)
    if K < 2: return None
    c = [0] + [cont(W[:j-1]) for j in range(1, l+1)] + [K]
    cp = [K] + [cont(W[j:]) for j in range(1, l+1)] + [0]
    cnt = {'r': 0, 'E0': 0, 'E2': 0, 'E7': 0}; best = None
    for r in range(1, K):
        X = []
        for j in range(l+2):
            y = c[j] * r % K
            X.append(y if 2*y <= K else y - K)
        v = max(F(abs(X[j]), c[j]*cp[j]) for j in range(1, l+1))
        assert v > F(2, 3), (W, r, v)
        best = v if best is None else min(best, v)
        n = [0]*(l+2)
        for j in range(1, l+1):
            t = W[j-1]*X[j] + X[j-1] - X[j+1]
            assert t % K == 0
            n[j] = t // K
        nz = [j for j in range(1, l+1) if n[j]]
        assert nz, (W, r)
        i = nz[0]
        if n[i] < 0:
            X = [-x for x in X]; n = [-x for x in n]
        z = lambda j: F(X[j], c[j]*cp[j])
        assert c[i]*X[i+1] == c[i+1]*X[i] - K*c[i]*n[i]
        cnt['r'] += 1
        if i == l:
            assert z(l) == n[l]; cnt['E0'] += 1
            continue
        a, b = F(c[i], c[i+1]), F(cp[i+1], cp[i])
        assert z(i) == (1 + a*b)*n[i] + b*z(i+1); cnt['E2'] += 1
        if W[i] == 1 and n[i] == 1:   # W[i] is w_{i+1}
            beta, alpha = F(cp[i+2], cp[i+1]), 1/(1+a)
            assert 1/b == 1 + beta and alpha == F(c[i+1], c[i+2])
            T = F(X[i+2], c[i+2]*cp[i+1])
            assert T == z(i+1) - (n[i+1]-a)*(1+alpha*beta)
            assert (T == beta*z(i+2)) if i+2 <= l else (T == 0 and beta == 0)
            cnt['E7'] += 1
    return cnt, best

if __name__ == "__main__":
    t0 = time.time()
    tot = {'r': 0, 'E0': 0, 'E2': 0, 'E7': 0}; words = 0; mn = None
    def run(words_iter):
        global words, mn
        for W in words_iter:
            res = check(W)
            if res is None: continue
            words += 1
            for k in tot: tot[k] += res[0][k]
            if mn is None or res[1] < mn[0]: mn = (res[1], W)
    for L in range(1, 6): run(itertools.product(range(1, 6), repeat=L))
    for L in range(6, 9): run(itertools.product(range(1, 3), repeat=L))
    for L in range(1, 4): run(itertools.product((1, 7, 13), repeat=L))
    run([(5,1,1,1,3,1,1,1,5), (2,5,1,1,1,5,1,2,1), (5,1,5), (1,1,1,1,1,1,1,1,1,1)])
    print("words", words, "residues", tot['r'], tot)
    print("min v", mn[0], float(mn[0]), mn[1])
    # final algebra used in case n_{i+1}=0: (1-3a)(1+4a) = 1 + a - 12 a^2
    # degree-2 polynomials in a: agreement at 3 points is equality
    assert all((1-3*a)*(1+4*a) == 1 + a - 12*a*a for a in (F(0), F(1), F(2)))
    print("poly identity ok")
    print("ALL CHECKS PASSED elapsed %.1fs" % (time.time()-t0))
