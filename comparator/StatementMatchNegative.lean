module
public import FamilyJ

/-! Negative control for the statement-matching check. The expected statement
uses 25048 instead of 25049. The `example` must fail with a type mismatch. -/
open FoldChart FoldScale IntervalCut

example : ∀ (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N),
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25048^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N :=
  fun N large => eventual N large
