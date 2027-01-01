# Claims and proof obligations

> **v1.1.0 update (1 January 2027).** The obligation described below as open,
> constructing `FoldEnvelope.Family J` from the chart, is now proved in Lean at the
> chart budget. `familyJ : FoldEnvelope.Family FoldChart.J_budget` in `lean/FamilyJ.lean`
> is assembled from `FoldFinish.rows` by `FamilyJ.family_of_rows`. The root theorems
> `everyLength` and `eventual` apply `FoldEnvelope.everyLength` and `FoldBinary.eventual`
> to `familyJ`, so they need only their length conditions: `0 < N` for `everyLength`,
> and `cap (cutoff J_budget) < N` for `eventual`. Their axioms are `propext`,
> `Classical.choice` and `Quot.sound` only (`checks/family-j/axiom-audit.log`).
> The text below this notice describes the v1.0.x state and is kept as history.
>
> Still outside Lean in v1.1.0: the elementary real comparisons from the integer
> endpoints to C₄c ≤ 2.5049 (from `eventual`) and to C₄c ≤ 80/√1020 < 2.5049 (from
> `everyLength`), the bound total(G,N) = |{i < N : G i = 1}| ≤ r₃(N),
> the varying-block limiting argument that gives C₄c ≤ √(8 log₂(6250/3629)), and the
> compactness route of the main preprint, §§5–8. The result is an upper bound only.

## Historical conditional development — v1.0.x

The rest of this file describes v1.0.x. The current proof boundary is in the notice at the top.

### The computer-assisted argument

The claimed bound uses the exact fixed-chart parameters in §§1–2, the
mixed-carry arguments in §§3–4, and the geometric, volume and transfer
proofs in §§5–8 of the companion preprint. The discrete appendix replaces
part of that argument, but shares the chart, its signed invariant and the
input table. Checking the code alone is not a verification of these implications.

### The Lean fragment

The 22 Lean files use explicit module headers. The 116 names in endpoints.txt and 5 in binary/endpoints.txt
are the audited target list, **not** 121 separate new mathematical results.
Dependency counts include library declarations. Key entry points:

| Source | What the code supplies |
| --- | --- |
| FoldSigned, FoldMixed, FoldShear | Integer implications with explicit input inequalities, branch relations and cleared denominators. |
| FoldPrimitive | Scaled prefix arithmetic and splitting, not a derivation of all integrals. |
| Cut, HeightBins, LeastColumn, Transfer | Deterministic selection, payment consequences and separation on a first column. |
| FoldGate, FoldAll, FoldGrid, FoldScore | Exact integer comparisons, conditional AP-free extraction and score arithmetic. |
| FoldAverage, FoldScale, OddTransfer | Finite sum interchange, shift averaging from hits, power and bin budgets. |
| Envelope | Existence of the first covering scale, block loss amplification from 3629/6250 and an every-length implication. |

Read lean/Envelope.lean, especially **Family** and **everyLength**, together.
For a fixed J>0 the latter assumes Family J. For arbitrary positive N, it
chooses a positive t covering N with the previous scale strictly too small
unless t=1, and obtains a progression-free indicator G on [0,N) with

    N ≤ 204 J t · 2^(80 s t) · |G|,    s = 1,000,000.

In v1.0.x, Family J was a real mathematical obligation. In v1.1.0 it is proved at J = J_budget; see the notice above. It requires, at all relevant
scales and lengths, a finite family of shifted indicators, pointwise shift
hits at the input rate ((3629/6250)^s / 5000)^(51t), an integer height,
payment for every accepted nonconstant AP, and a uniform bound on the
height keys. See FoldAll.Pays for the exact antecedent and conclusion.
The constant J here is a key budget, not the separation parameter in
the appendix. The theorem does **not** construct the family from the chart.
Axiom checks cannot discharge an explicit premise.

What is outside the formalization: full branch semantics and induction,
linkage to the actual rational integration and table, uniform discrepancy
on shifted grids, construction of that family and height for arbitrary
lengths, the alternative compactness proof and the final real asymptotic
limit. The full theorem has no Palomar or external verification claim. (v1.1.0 is not submitted to Palomar.)

### Exact integer form of the eventual bound

Read lean/BinaryBound.lean with the one-page supplement. FoldBinary.eventual
uses the same premise Family J. For N > cap (204 J + (80 s + 3)) it supplies
E, U and an AP-free G supported in [0,N) with

    2^E < N,    10000² U² < 25049² E,    N ≤ 2^U · |G|.

This absorbs the polynomial overhead before taking logarithms, without a real
limit in Lean. The implication from these integer inequalities to the stated
real coefficient is elementary but not part of the Lean signature. The exact
comparison FoldBinary.strictMargin uses no axioms. The terminal declaration
uses propext, Classical.choice and Quot.sound. See checks/BinaryBound.log.
The two exported dependency graphs overlap; do not add their node counts.
