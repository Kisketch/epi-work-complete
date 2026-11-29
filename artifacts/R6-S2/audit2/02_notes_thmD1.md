# audit2 / 02 notes after reading printed Sec. 9 (lines 1343-1709); Sec. 10 not yet read, no source proof opened
Hand check, all by re-derivation:
 1.1-1.4: base n=-1 of determinant OK; eps_{-1}=-1; (U1) n>=0; (U2) n>=-1; (U3) n>=1. ok.
 Step 2: integer system ok, recurrence from n_tilde>=1; |u eps_i|<=|u|. ok. KL=infinity excluded by assumption KL<1/sqrt3. ok.
 Step 3: 25/27, 144/147 numerics ok. Step 4: n-1>=1 needed for theta_{n-1}<1: guaranteed as n_bar>=1. ok.
 Step 5 identity ok. Step 6: 12/7 identity, monotone numerator, min value 0 -> S<=12/7, ok (non-strict, then Gamma*12/7<1).
 6.2 indices: n+-1>=n_bar+1 ok. 6.3: S+S'=12/(2+Psi) ok; 6.4 ok: tight iff phi=psi, 2+Psi=6/sqrt3, matches sqrt3.
 Step 7: needs three consecutive defects only (infinite-tail difficulty avoided by reconstruction (U7)). (U7)-(U13) re-derived ok.
 7.3: all eight bounds ok, letters at n^-, n, n^+ used only; 7.4 8*Delta<=3Gamma+1; 7.5 15F<=5Gamma; 7.6 Gamma>=3/5. ok
 Step 8 ok (inf in [0,inf], nonempty set).
 Uses Gamma<3/5 only in step 5/7; 1/sqrt3 only in step 6. No Lemma 0 / Cor 0 used: sentence l.161-162 confirmed.
 Sign flip in Step 7: only recurrence, |Z|<=Gamma, defect positions used: confirmed.
Script to write: exact symbolic identities (sympy) for U3-U5,U7-U13; brute check of 7.3 over random partial quotients;
 negative controls: Gamma slightly above 1/sqrt3 with sqrt3 data must violate Step 6 conclusion (letter-2 defects exist).
