# audit2 / 01 notes after reading printed Sec. 7-8 (lines 1040-1342), before Sec. 9-10, before any source proof
Thm C(i) printed proof, line by line (hand check):
 Steps 1-2 ok (chi_0=chi_{l+1}=0 because d_K=0; tie allowed). Step 3 ok (i=1 trivial induction; sign flip keeps i).
 Step 4 ok. Step 5 (E2) ok: divide (E1) by c_i c_{i+1} c'_i. Step 6 ok: (E4) uses only <=2/3, equality admitted; gamma>0 strict
 since i>=1. Step 7 ok: (Sp) at j=i+1<=l; case i+2=l+1 handled. Step 8: three cases ok; strictness from 1+gamma>1, gamma^2>0, 1/3>0.
 Equality v(r)=2/3 is excluded (HC is non-strict). No use of gcd(sigma,K)=1 -> l.476 sentence remains true for Sec. 8.
 Step 9/Cor ok. Circularity: C(i) uses only Sec.7 steps 1,2. B(ii) lower bound and K=1 do not use (i): ok.
To script: identities (E1),(E2),(E7) exact on random words w/ artificial mu; exhaustive v(r)>2/3; algebra of step 8.

# Pre-notes for Sec. 9 (before opening l.1344)
 Own plan for D(i): let C<1/sqrt3, R_n<=C for n>=n0; carries m_n. Put eta_n = signed y_n/theta_n. Pair relation between indices
 n, n+1: theta_n, theta_{n+1} expressed through s=q_n/q_{n+1} in (0,1], t=1/alpha_{n+2} in (0,1):
 theta_n = s... (theta_n = t' style) theta_{n+1}=t/(1+st)... must be re-derived and checked by script.
 Danger: (a) the "first non-zero carry" trick of Sec. 8 is NOT available for an infinite tail (no smallest index where the
 past is zero) - so what replaces it? (b) needs limiting sup/inf of some quantity -> attention to attainment & to limsup of
 quantity over INFINITELY many carry indices; (c) constants uniform in s,t although closed region not compact at t->0;
 (d) w=1 and w=2 positions; (e) adjacent carry pattern like + at each step (sqrt3 extremal has some carry pattern: check).
