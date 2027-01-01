# Dot · Round 1 · Statement fidelity

**Verdict.** The Lean endpoints suffice for the claimed upper bound on the binary Behrend coefficient. They are stronger finite certificates in a different language. Neither is literally a theorem about a real limsup, and a limsup upper bound alone would not recover the specified witnesses, cutoff or an eventual inequality at its exact endpoint.

Paths below start in the Family-J workspace. Release modules are in fs25049-work/erdos142-folded-seam-25049/lean, chart and payment modules in family-j-proto/lean, and the final assembly in dot. I compared the sources with logs/FamilyJ.log. That log lists only propext, Classical.choice and Quot.sound for all three declarations. This is a source review using existing build evidence.

## What the family supplies

* FoldScale.lean defines s = 1,000,000, B = 10^14 + 1 and Q(t) = 2^(20st) + 1. FoldChart.lean defines J0 = 10^13, A_star = 4 J0² + 1 and J_budget = 4 A_star^s. Write J for J_budget and m = 51t. The separation parameter in Odd-Grid is J0.
* Envelope.lean, FoldEnvelope.Family, quantifies over **all** positive natural t and N with N ≤ Q(t)^(sm). For each pair there exist S > 0, natural-valued F(j,i), integer H(j,i) and a common integer w > 0. Only j < S counts. Repeated sets are allowed. For every i < N, the number h of hits satisfies S(3629^s)^m ≤ h(5000·6250^s)^m. Thus h/S ≥ ((3629/6250)^s/5000)^m. This is pointwise coverage, not just an average over inputs.
* Every indexed F is an indicator supported below N. On accepted inputs, 0 ≤ H < JmQ²w. FoldAll.Pays in FoldAll.lean requires a < c, a+c = 2b, c < N and all three entries accepted. C4cHeight.largeDefect in HeightBins.lean permits either sign with absolute value ≥ 2w. Within a single width-w bin the absolute defect is strictly smaller. Double counting first selects an index, then a largest bin. No effective search complexity is promised.
* dot/FamilyJ.lean proves the closed proposition familyJ via FamilyJ.family_of_rows FoldFinish.rows. FoldAssembly.lean uses FoldCount.block, FoldProduct.family_hits, FoldPayPivot.family_pays and FoldChart.familyH_range with S = B^(sm) and w = 1. FoldChart.familyH floors 4Q² times totalScore. The root results apply FoldEnvelope.everyLength and FoldBinary.eventual to J_budget_pos and familyJ. Their general antecedents are discharged. The older release on its own does not supply that proof.

## Reading the set and checking endpoints

Cut.lean defines IntervalCut.total f 0 = 0 and total f (n+1) = total f n + f n. IsIndicator bounds every natural value by one. Supported N makes every entry at or above N zero. Hence total G N is exactly the cardinality of A = {i < N | G i = 1}. It includes 0 and excludes N. IntervalCut.APFree forbids a < c and a+c = 2b with all three entries 1. Reversal covers descending triples, and b is strictly internal. Equal triples are allowed. Adding one bijects A onto its translate in {1,…,N} and preserves the equation. This introduces no N+1 in the estimate.

**everyLength.** For each N > 0 there exist a positive natural t and such an indicator G with

    N ≤ cap(t),   t = 1 or cap(t−1) < N,
    N ≤ 204 J t · 2^(80st) · total G N.

FoldEnvelope.cap(t) = 2^(1020 s² t²). FoldScale.capacity proves cap(t) ≤ Q(t)^(sm). Equality holds for the even base 2^(20st) raised to sm, not for the odd Q at positive t. The cap is strictly increasing. At N = cap(k), k ≥ 1, the least scale is k. At cap(k)+1 it is k+1. At N = 1 the t = 1 clause matters because cap(0) = 1. Zero length is excluded. This result has a prefactor and does not assert the clean decimal estimate at small N.

**eventual.** FoldBinary.cutoff(J) = 204J + (80s + 3). For every N strictly greater than cap(cutoff(J)), there exist naturals E,U and an indicator as above satisfying

    2^E < N,   10000² U² < 25049² E,   N ≤ 2^U · total G N.

The first covered length is cap(cutoff(J))+1. At equality only the all-length guarantee applies from these two statements. Witnesses can vary with N. BinaryBound.lean uses scaleLarge to force t > cutoff(J), so t−1 > 0 and the previous-cap alternative holds. It takes E = 1020s²(t−1)² and U = (80s+3)(t−1). These formulas describe the proof, not additional conjuncts in the exported type. growth absorbs 204Jt ≤ t² ≤ 2^(2t). strictMargin has positive right-minus-left difference 1,401,019,999,100,000,000 before multiplication by (t−1)². expGate then gives the strict square inequality.

## Real comparison and separate limit

E > 0 follows from strictness. Thus U < (25049/10000)√E < 2.5049√(log₂ N). With r₃(N) the maximum progression-free size, r₃(N) ≥ |A| ≥ N2^(−U) > N2^(−2.5049√(log₂ N)). Consequently the limsup of log₂(N/r₃(N))/√(log₂ N) is at most 2.5049. This final step uses real monotonicity outside Lean. A strict pointwise inequality alone need not give a strict limsup inequality. Independently, the least-scale bound divided by √(log₂ N) has limsup at most 80/√1020 since log₂(204Jt) = o(t) and t/(t−1) tends to one.

The main paper instead retains μ ≥ (3629/6250)^s / 10000 for arbitrarily large fixed blocks. For each fixed s take N to infinity with the trim constants fixed. Then let the admissible loss per digit approach log₂(6250/3629) + 14/s and let s grow. This yields C₄c ≤ C_lim, with

    2.50484990840 < C_lim = √(8 log₂(6250/3629)) < 2.50484990842 < 2.5049.

The left inequality bounds the expression only. The Lean family fixes s and does not prove this varying-block limit or an eventual estimate at equality with C_lim. No lower bound on C₄c, optimality or resolution of Erdős #142 follows.

For an independent integer check I summed 2z^k/k for odd k = 1,…,35 with z = (x−1)/(x+1) for x = 6250/3629 and 2. At scale 10^30 I rounded each term down, added 18 units for rounding to the upper sum and rounded the tail bound 2z^37/(37(1−z²)) up. Comparing the squared decimal endpoints by cross multiplication with opposite bounds on the denominator gives both strict inequalities. This agrees with exact/compare.py and checks/comparison.txt.
