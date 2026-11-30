# audit2 / 00 pre-read notes (written BEFORE reading any new printed proof and before any source proof)

Read so far, in order: injected CLAUDE.md + memory index + git status/log titles (unavoidable);
task prompt; AGENTS.md; .claude/agents/skeptic.md; `diff` line ranges old(7b86f4e)/new; `grep` of
environment names/section titles; paper lines 40-105 (header comment NEW-6..14, preamble), 140-287 (intro
statements), 463-800 (definitions, preliminaries, Lemma S1 statement). NOT yet read: lines 1-39, abstract,
288-460, 1132-1971 (new proofs), any file in proofs/, research/, formal/, logs/.

## Thm C(i): K>=2, r != 0 mod K  =>  v(r)=max_i d_K(c_i r)/(c_i c_i') > 2/3 (STRICT)
Must show: exists i with 3 d_K(c_i r) > 2 c_i c_i'. Expected route: contradiction from
3 d_K(c_i r) <= 2 c_i c_i' for ALL i (with equality allowed!), choose signed x_i = c_i r - s_i K of minimal
absolute value, boundary x_0=0 (c_0=0), x_{l+1} = 0 mod K, carries m_i in Z of x_{i+1}-w_i x_i-x_{i-1}=K m_i,
show no carry can occur -> x_i = c_i x_1 and then x_{l+1}=K x_1 -> contradiction with |x_l| small or r != 0.
Possible failures:
 - equality v(r)=2/3 not excluded; tie |x_i|=K/2 (sign choice);
 - l=1 (no neighbours), l=2, i=1 and i=l endpoint conventions c_0=0, c'_{l+1}=0, K_{[1,-1]}=0;
 - w_i = 1 positions (carry +-1 really possible with constant 2/3; consecutive carries; carries at the end);
 - cases closed "by symmetry" (reversal W -> W^rev maps r to what? need c_i r <-> c'_i s: requires s = c_l r and sign);
 - last index: does x_l/c_l' relate to r (K | r only if K | c_l r and gcd=1)? hidden use of gcd(sigma,K)=1, which the
   paper says (l.476) "is not used in this paper" -> CHECK THIS SENTENCE against Sec. 8.
 - K=1 vs K>=2; statement vacuous for K=1; min over empty set.
 - symbol clashes: theta_n, epsilon_n, t, sigma, D(m,n), kappa.
Sanity: exhaustive check over small words; negative control: constant 0.70 must FAIL on the 41-letter word.

## Thm C(ii): from (i)+B(ii): nu=min(1,m*) and m* a minimum over a FINITE NON-EMPTY set -> strict survives. K=1: 1>2/3.
 inf over W: only >=. Check K>=2 => Z/K\{0} nonempty. Check chain B(i)->B(ii)->C(ii) not circular.
## Cor twothirds: A + C(ii). Infimum over class only >=.

## Thm D(i): every irrational alpha, every beta outside lattice: limsup R_n >= 1/sqrt3
Must show: if R_n <= c < 1/sqrt3 for all n>=n0 then beta in lattice. Carries m_n=y_{n+1}-a_{n+1}y_n-y_{n-1}.
Need (1) all carries eventually 0 => lattice (Sec. 4 argument, must be applicable w/out 1/4 hypothesis);
(2) infinitely many nonzero carries impossible. |m_n| <= c(theta_{n+1}+a theta_n+theta_{n-1}).
Possible failures:
 - strictness/uniformity: c<1/sqrt3 fixed vs. pointwise R_n<1/sqrt3; claim is limsup>=, so equality allowed;
 - theta_n < 1/2 or theta_n+theta_{n-1}<1 facts quoted without proof; n=0 indices; q_{-1}=0;
 - a_{n+1}=1 and =2 cases (sqrt3 has 1,2: extremal, so a case must be tight exactly there);
 - unbounded partial quotients (no compactness); tie choices of y_n; |m_n| could be 2?;
 - sequences of consecutive carries +-; infinite descent needs to be monotone/with strictly bounded gain;
 - circular use of Cor 4.2 (1/4) claimed not used; "its proof uses neither" must be checked;
 - KL=infinity trivial case must be covered.
Sanity: sqrt3 reaches equality, so any step yielding > 1/sqrt3 uniformly is wrong.

## Thm D(ii): alpha=sqrt3, bh=(3-sqrt3)/6; |R_n - 1/sqrt3| < 1/(2 q_n) for EVERY n>=0.
q_n bh = (3q_n-p_n)/6 - eps_n/6. Need residues of 3q_n-p_n mod 6 (expected period 4: 2,1,4,5 -> dist 1/3 even n, 1/6 odd n),
p_n^2-3q_n^2 = -2 (n even), +1 (n odd), theta_n = |p^2-3q^2| q/(q sqrt3+p).
Possible failures: n=0,1 edge of the strict inequality; nearest integer correctness; sign of eps; bh not in lattice needs
1/6 not integer + irrationality of sqrt3; theta_0 = |sqrt3-1| (not ||sqrt3||) convention at n=0.
CF [1;1,2,1,2,...] indexing: a_0=1,a_1=1,a_2=2.
## Thm D(iii): c*(sqrt3)=1/sqrt3 attained (i)+(ii); kappa_*=min. Straight combination. 1/sqrt3 < 2/3 consistent w/ C.
## Remark no-extension: needs sqrt3 not block-Hurwitz: bounded PQ + uniqueness of expansion; W empty too.
