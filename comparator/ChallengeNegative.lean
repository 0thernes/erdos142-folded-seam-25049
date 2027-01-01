module
public import FoldChart
public import BinaryBound

@[expose] public section
/-! Negative control, NOT part of the release check. Same as Challenge.lean except
that the eventual bound uses 25048 in place of 25049. The comparator must reject it. -/
open FoldChart FoldScale IntervalCut

theorem familyJ : FoldEnvelope.Family FoldChart.J_budget := sorry

theorem everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N := sorry

theorem eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25048^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N := sorry
