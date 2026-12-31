# Claims and proof obligations

## The computer-assisted argument

The claimed bound uses the exact fixed-chart parameters in §§1–2, the
mixed-carry arguments in §§3–4, and the geometric, volume and transfer
proofs in §§5–8 of the companion preprint. The discrete appendix replaces
part of that argument, but shares the chart, its signed invariant and the
input table. Checking the code alone is not a verification of these implications.

## The Lean fragment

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

Family J is a real mathematical obligation. It requires, at all relevant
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
limit. The full theorem has no Palomar or external verification claim.

## Exact integer form of the eventual bound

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
