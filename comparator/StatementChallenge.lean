module
public import Envelope
public import BinaryBound
public import FoldChart

@[expose] public section
/-! Minimal trusted challenge for the statement-matching check.
It imports only the modules that define the vocabulary of the three statements:
`Envelope` (`FoldEnvelope.Family`, `FoldEnvelope.cap`), `BinaryBound`
(`FoldBinary.cutoff`) and `FoldChart` (`FoldChart.J_budget`), together with the
modules those import (`FoldScale` for `s` and `Q`, `Cut` for `IsIndicator`,
`Supported`, `APFree`, `total`). It does not import `FamilyJ` or any module that
proves the family. The three theorems restate `familyJ`, `everyLength` and
`eventual` exactly as in `lean/FamilyJ.lean`, with `sorry`. -/
open FoldChart FoldScale IntervalCut

namespace StatementChallenge

theorem familyJ : FoldEnvelope.Family FoldChart.J_budget := sorry

theorem everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N := sorry

theorem eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N := sorry

end StatementChallenge
