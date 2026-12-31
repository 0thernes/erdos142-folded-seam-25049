module
public import Std

@[expose] public section

namespace FoldGate
-- The exponent comparison is a closed integer computation, reduced in the kernel.
theorem smallPower : (6250:Nat)^700 < 2^549 * 3629^700 := by decide +kernel
theorem overhead : (10000:Nat) < 2^14 := by decide
theorem lossRatio : (549:Nat)*1000000 + 14*700 < 784314*700 := by decide
theorem strictGate : (8:Nat)*784314*10000^2 < 25049^2*1000000 := by decide
theorem below : (25049:Nat)*1000 < 2505*10000 := by decide

-- First nonzero column of a pair of distinct ordered inputs separated by h.
theorem separatingColumn (Q h R : Nat) (_hQ : 2 ≤ Q) (hh : 0 < h) (hr : h < Q^R) :
    ∃ i : Nat, i < R ∧ Q^i ∣ h ∧ ¬ Q^(i+1) ∣ h := by
  induction R with
  | zero => simp at hr; omega
  | succ R ih =>
    by_cases hd : Q^R ∣ h
    · refine ⟨R, Nat.lt_succ_self _, hd, ?_⟩
      intro hd2
      exact (Nat.not_le_of_gt hr) (Nat.le_of_dvd hh hd2)
    · have aux : ∀ n : Nat, Q^0 ∣ h → ¬ Q^n ∣ h →
          ∃ i : Nat, i < n ∧ Q^i ∣ h ∧ ¬ Q^(i+1) ∣ h := by
        intro n hzero
        induction n with
        | zero => exact fun hnot => False.elim (hnot hzero)
        | succ n step =>
          intro he
          by_cases hn : Q^n ∣ h
          · exact ⟨n, Nat.lt_succ_self _, hn, he⟩
          · obtain ⟨i,hi,ha,hb⟩ := step hn
            exact ⟨i,by omega,ha,hb⟩
      obtain ⟨i,hi,ha,hb⟩ := aux R (by simp) hd
      exact ⟨i,by omega,ha,hb⟩

theorem separationNumerator (Q h i t : Nat) (ht : h = Q^i * t)
    (hnd : ¬ Q^(i+1) ∣ h) : ¬ Q ∣ t := by
  rintro ⟨v,hv⟩
  exact hnd ⟨v,by rw [ht,hv,Nat.pow_succ,Nat.mul_assoc]⟩

theorem binExclusion (x y z l w : Int) (hx : x < l+w) (hz : z < l+w)
    (hy : l ≤ y) (pay : 2*w ≤ x+z-2*y) : False := by omega
end FoldGate
#print axioms FoldGate.smallPower
#print axioms FoldGate.overhead
#print axioms FoldGate.lossRatio
#print axioms FoldGate.strictGate
#print axioms FoldGate.below
#print axioms FoldGate.separatingColumn
#print axioms FoldGate.separationNumerator
#print axioms FoldGate.binExclusion
