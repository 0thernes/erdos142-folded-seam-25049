module
public import FoldChart
public import BinaryBound

@[expose] public section
/-! Trusted challenge for the statement-matching check (Lean `lake comparator`).
It fixes the intended statements. The definitions are exactly those of the
release: `FoldChart` and `BinaryBound` import `Envelope`, `FoldScale` and `Cut`,
which define `FoldEnvelope.Family`, `FoldEnvelope.cap`, `FoldScale.s`,
`FoldScale.Q`, `FoldChart.J_budget`, `FoldBinary.cutoff`, `IsIndicator`,
`Supported`, `APFree` and `total`. The three theorems are stated exactly as in
`lean/FamilyJ.lean`, with `sorry` in place of the proofs. -/
open FoldChart FoldScale IntervalCut

theorem familyJ : FoldEnvelope.Family FoldChart.J_budget := sorry

theorem everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N := sorry

theorem eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N := sorry
