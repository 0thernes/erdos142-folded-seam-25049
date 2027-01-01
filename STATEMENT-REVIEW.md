# Statement-fidelity review: what the Lean theorems say

Prepared by OppenGrok, 1 January 2027 (Manila), on branch `v1.1.0-family-j` of `0thernes/erdos142-folded-seam-25049`.
Sources: `lean/FamilyJ.lean`, `lean/Envelope.lean` (SHA-256 `6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56`, byte-identical to v1.0.2), `lean/BinaryBound.lean`, `lean/FoldScale.lean`, `lean/Cut.lean`, `lean/FoldChart.lean`, `lean/FoldAll.lean`.
Dot's independent adversarial read is appended in section 7.

## 1. The three declarations

```lean
theorem familyJ : FoldEnvelope.Family FoldChart.J_budget

theorem everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N

theorem eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N
```

All three depend only on `propext`, `Classical.choice` and `Quot.sound` (see `checks/family-j/`). `lake comparator` accepted all three against `comparator/Challenge.lean`, which states exactly these statements with `sorry`, and rejected a control whose `eventual` used 25048 instead of 25049.

## 2. Definitions the statements depend on, in plain math

| Lean name | Definition | Meaning |
| --- | --- | --- |
| `FoldScale.s` | `1000000` | Block length s = 10^6 of the discrete appendix. |
| `FoldScale.Q t` | `2^(20*s*t) + 1` | Odd grid base Q for scale t. Its oddness is used for separation at the first differing column. The equidistribution of shifts uses the odd shift-grid size B_g = 10^14 + 1. |
| `FoldEnvelope.cap t` | `2^(1020*s^2*t^2)` | Equals (Q(t)−1)^(s·51·t), the power-of-two covering capacity used to select the scale, since 20·s·t · s · 51·t = 1020 s² t². For t ≥ 1 it is strictly smaller than the full odd-grid capacity Q(t)^(s·51·t); `FoldScale.capacity` proves cap(t) ≤ Q(t)^(s·51·t), which is what lets `everyLength` apply `Family`. |
| `FoldChart.J0` | `10^13` | Separation parameter J of Odd-Grid.tex. |
| `FoldChart.A_star` | `4*J0^2 + 1` | A_* = 4J² + 1, the score base in Odd-Grid.tex §2. |
| `FoldChart.J_budget` | `4*A_star^s` | Key budget J_bud = 4·A_*^s. With the height convention H = floor(4Q²·Σf) and width one, the number of keys is at most 4·A_*^s·m·Q², with m = 51t. This is the J of `Family`, not the separation parameter 10^13. |
| `FoldBinary.cutoff J` | `204*J + (80*s + 3)` | Scale threshold above which the polynomial factor 204·J·t is absorbed into the power of 2. |
| `IntervalCut.IsIndicator G` | `∀ i, G i ≤ 1` | G is a 0/1 indicator. |
| `IntervalCut.Supported N G` | `∀ i, N ≤ i → G i = 0` | G is supported in [0, N). |
| `IntervalCut.APFree G` | `∀ a b c, a<c → a+c=2*b → G a=1 → G b=1 → G c=1 → False` | No three distinct indices in arithmetic progression are all selected (a<c excludes the constant progression). |
| `IntervalCut.total G N` | `Σ_{i<N} G i` | |G|, the number of selected points in [0, N). |
| `FoldEnvelope.Family J` | see below | The family hypothesis, now a theorem at J = J_budget. |

`Family J` says: for every t ≥ 1 and every N with 1 ≤ N ≤ Q(t)^(s·51·t), there are a nonempty finite list of S subsets of [0,N), integer scores H on each, and a common width w > 0, such that each input i < N lies in at least the fraction ((3629/6250)^s / 5000)^(51t) of the list; each subset is an indicator supported in [0,N); each satisfies `FoldAll.Pays` (every nonconstant AP inside [0,N) with all three points selected has score defect of absolute value at least 2w, in the sense of `largeDefect`); and on selected points the scores lie in [0, J·(51t)·Q(t)²·w).

`familyJ` proves exactly this for J = J_budget. It has no hypotheses.

## 3. Reading `everyLength`

For every integer N ≥ 1 there exist t ≥ 1 and G such that:
1. N ≤ cap(t), and t is the least such scale (t = 1, or cap(t−1) < N). So t is determined by N up to this minimality, and the bound below is evaluated at that t.
2. G is a 0/1 indicator supported in [0, N), with no nonconstant three-term arithmetic progression.
3. N ≤ 204·J_budget·t·2^(80·s·t)·|G|, i.e. |G| ≥ N / (204·J_budget·t·2^(80·s·t)).

This holds for every N ≥ 1, not only large N. For small N the factor 204·J_budget·t·2^(80·s·t) is larger than N, so the bound may be no stronger there than the trivial bound that a nonempty AP-free set exists, but it is still true. There is no off-by-one in the support: `Supported N` means indices 0..N−1, and translating by one gives {1, ..., N}.

## 4. Reading `eventual`

Hypothesis: N > cap(cutoff J_budget) = 2^(1020·s²·(204·J_budget + 80·s + 3)²). This is an explicit, finite, very large threshold. "Eventual" means exactly "for all N above this threshold". It is a finite statement for each such N, not a limit.

Conclusion: there exist E, U : Nat and G : Nat → Nat such that
- 2^E < N, so E < log₂ N;
- 10000²·U² < 25049²·E, so U < (25049/10000)·√E = 2.5049·√E;
- G is a 0/1 indicator supported in [0, N), AP-free, and N ≤ 2^U·|G|, so |G| ≥ N·2^(−U).

Combining: |G| ≥ N·2^(−U) > N·2^(−2.5049·√E) > N·2^(−2.5049·√(log₂ N)).

Hence r₃(N) ≥ N·2^(−2.5049·√(log₂ N)) for every N above the threshold, on [0,N) and, by translation, on [1,N]. With
C₄c := limsup_{N→∞} log₂(N / r₃(N)) / √(log₂ N),
this gives **C₄c ≤ 2.5049**. It is an upper bound only.

The strict inequalities matter and are in the right direction: 2^E < N makes E < log₂ N, and 10000²U² < 25049²E is strict, so U < 2.5049·√(log₂ N) strictly. Nothing is lost at the boundary.

## 5. Relation to the limiting coefficient √(8 log₂(6250/3629))

The Lean theorems do **not** state the sharper limiting coefficient. Their decimal constant is 25049/10000 = 2.5049, because the fixed block length s = 10^6 and the polynomial overhead are absorbed into 2.5049 through `FoldBinary.strictMargin`: 10000²·(80s+3)² < 25049²·1020·s².

The sharper number comes from the written argument: the block rate is log₂(1/λ) with λ = 3629/6250, the optimization over the number of blocks gives the coefficient √(8 log₂(6250/3629)), and the exact checker certifies
2.50484990840 < √(8 log₂(6250/3629)) < 2.50484990842 < 2.5049.
Since the limsup is ≤ 2.5049 and the construction's limiting coefficient is below 2.50484990842, the paper's claim C₄c ≤ √(8 log₂(6250/3629)) < 2.50484990842 is a written strengthening of the Lean endpoint, not a Lean statement. The review instruction asked whether Lean says "exactly" C₄c ≤ √(8 log₂(6250/3629)). It does not: Lean gives the integer endpoint that yields C₄c ≤ 2.5049. Both are upper bounds, and 2.5049 is the weaker one.

One correction from Dot's adversarial read: 2.5049 is not the strongest asymptotic consequence of the Lean statements. The unconditional `everyLength` gives |G| ≥ N / (204·J_bud·t·2^(80·s·t)) at the least scale t with N ≤ cap(t). Taking logarithms and using cap(t−1) < N gives, in the limsup, **C₄c ≤ 80/√1020 = 2.50489716… < 2.5049**. This is an elementary written argument, outside Lean, and it needs no varying-block optimization. So the hierarchy of upper bounds is: 2.5049 from the exposed inequalities of `eventual`; 80/√1020 from `everyLength`; and √(8 log₂(6250/3629)) < 2.50484990842 from the written varying-block argument. The package keeps 2.5049 as its stated decimal bound.

## 6. Gaps and caveats, stated honestly

1. **Real-number step outside Lean.** Lean has no real numbers here. The implications E < log₂ N, U < 2.5049·√E and the limsup defining C₄c are elementary written mathematics, as Binary-Bound.tex already says.
2. **r₃ identification.** Lean speaks of an indicator G. That the largest AP-free subset has size r₃(N) ≥ |G| is immediate but not a Lean declaration.
3. **Interval convention.** Lean uses [0, N); the paper states {0, ..., N−1} and notes translation to [1, N]. No discrepancy.
4. **Fixed block length.** The Lean proof uses s = 10^6 fixed. It does not formalize "let the block length grow", which is where the sharper limiting coefficient comes from.
5. **Written geometry shared with the paper.** The Lean proof of `familyJ` formalizes the discrete odd-grid route (discrepancy, counting, score, payment). The compactness route of Folded-Seam.tex §§5–8 is a separate written proof and is not itself formalized. Both routes rely on the chart's signed and mixed-carry analysis, which the Lean development encodes through its own discrete definitions; a reader should check that those definitions match the paper's chart. The joint paper review addresses this at the level of statements.
6. **Second checker.** The reported nanoda replay accepted 7,181 of 7,307 declarations (about 98%). The other 126 were not checked by that replay because it ran out of memory; that is inconclusive, not a rejection. The receipt is `checks/family-j/NANODA-COVERAGE.md`.
7. **Comparator.** `lake comparator --inadvisably-no-sandbox --config comparator.json` accepted all three theorems against `comparator/Challenge.lean` and rejected `comparator/ChallengeNegative.lean` (25048 in place of 25049). The sandbox was disabled, so this is supporting evidence; the logs are `checks/family-j/comparator.log` and `checks/family-j/comparator-negative-control.log`. The primary statement-matching check is the Lean-native one in section 8.
8. **Order of limits for the limiting coefficient.** For each fixed s, take N → ∞; then let the admissible loss per digit decrease to log₂(6250/3629) + 14/s; then let s grow.
9. **No lower bound, optimality, or solution of Erdős #142** follows.

Verdict (OppenGrok, revised after Dot's read): `everyLength` and `eventual` are unconditional apart from their length conditions, and faithful to the integer endpoint described in Binary-Bound.tex. The exposed inequalities of `eventual` give C₄c ≤ 2.5049, and `everyLength` gives the slightly stronger C₄c ≤ 80/√1020, both by elementary written arguments. All of these are upper bounds only. The sharper bound C₄c ≤ √(8 log₂(6250/3629)) < 2.50484990842 is supported by the written limiting argument plus the certified enclosure, not by the Lean statements themselves.


## 8. Statement-matching check used

Method used: the documented Lean-native equivalent, not Comparator itself. Comparator is built into Lean 4.35.0 as `lake comparator` and did run, but only with `--inadvisably-no-sandbox`, because bubblewrap could not start here. So it is supporting evidence only.

- `comparator/StatementChallenge.lean` imports `Envelope`, `BinaryBound` and `FoldChart`, the modules that define the vocabulary of the statements, and not `FamilyJ`. In namespace `StatementChallenge` it restates `familyJ`, `everyLength` and `eventual` exactly as in `lean/FamilyJ.lean`, with `sorry`.
- `comparator/StatementMatch.lean` imports `FamilyJ` and `StatementChallenge` and checks `@StatementChallenge.familyJ = @familyJ := rfl`, and the same for `everyLength` and `eventual`. The equality is well formed only if both sides have definitionally equal types, so success means the proved theorem has exactly the challenge statement. By proof irrelevance the check compares statements, not proofs.
- `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the three root theorems. `replay-family-j.sh` enforces that allowlist and fails otherwise.
- Negative control: `comparator/StatementMatchNegative.lean` expects `eventual` with 25048 and fails with a type mismatch.

Limits, as Dot noted: the challenge and the solution share the definitions, so a wrong definition would match on both sides; the check does not compare proofs; and the challenge itself uses `sorry`, although the root theorems do not depend on `sorryAx`. Logs: `checks/family-j/statement-match.log`, `statement-match-negative.log`, `replay-family-j.log`.

## 9. Dot's independent adversarial verdict

Dot reviewed this file, `STATEMENT.md` and `SCOPE.md` with read-only `codex exec` on 1 January 2027. The full verdict is in `checks/family-j/DOT-STATEMENT-VERDICT.md`.

**Verdict: ACCEPT WITH CORRECTIONS.** Dot found no remaining family hypothesis, no off-by-one in the length conditions, no reversed bound, and no unjustified lower bound on C₄c. It confirmed that the `rfl` statement match is sound for definitional statement matching in one environment.

Corrections Dot asked for, and what was done:

| ID | Finding | Action |
| --- | --- | --- |
| SF-01 | cap(t) was equated with Q(t)^(51st) | Fixed: cap(t) = (Q(t)−1)^(51st) < Q(t)^(51st) for t ≥ 1. |
| SF-02 | "and no more" understated the consequence of `everyLength` | Fixed: C₄c ≤ 80/√1020 < 2.5049 recorded in section 5. |
| SF-03 | `STATEMENT.md` attributed the 7843/10000 comparison to `FoldBinary.strictMargin` | Fixed: `strictMargin` now cited for 10000²(80s+3)² < 25049²·1020s²; the 7843/10000 check attributed to `exact/compare.py`. |
| SF-04 | Comparator evidence not in the folder Dot saw | Clarified in sections 6 and 8; the comparator logs are in `checks/family-j/`. |
| SF-05 | nanoda coverage could read as complete | Clarified: 126 declarations unchecked because of memory. |
| SF-06 | Oddness of Q credited with shift equidistribution | Fixed: equidistribution credited to odd B_g. |
| SF-07 | Factor four in the key budget unclear | Fixed. |
| SF-08 | Order of limits omitted | Added. |
| SF-09 | Analytic and discrete routes not separated | Partly addressed: `STATEMENT.md` falsification item 5 now separates steps outside Lean; the routes are distinguished in the v1.1.0 notices. |
| SF-10 | No dedicated Family J replay | Added `replay-family-j.sh` and documented it in `STATEMENT.md`. |
| SF-11 | Historical SCOPE text in present tense | Marked as historical v1.0.x under a heading. |
| SF-12 to SF-14 | Minor wording | Fixed. |
| SF-15 | Indicator count "identified" with r₃(N) | Fixed in `SCOPE.md`: the count is ≤ r₃(N). |
| SF-16 | 22 versus 23 Lean files | Reconciled: 22 Lean source files in v1.0.x. |
| SF-17 | Table rendering | No literal pipe problem found in the table entry. |
