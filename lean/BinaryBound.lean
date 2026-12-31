module
public import Envelope

@[expose] public section

/-! A pure integer sufficient inequality for the exact eventual split.
This file still has the geometric Family premise. -/
namespace FoldBinary
open IntervalCut FoldEnvelope
open FoldScale (s)

def cutoff (J : Nat) := 204*J+(80*s+3)

theorem scaleLarge {J N t : Nat} (h : cap (cutoff J)<N)
    (hN : N≤cap t) : cutoff J<t := by
  apply Classical.byContradiction
  intro hc
  have hle : t ≤ cutoff J := Nat.le_of_not_lt hc
  have hp : cap t ≤ cap (cutoff J) := by
    unfold cap
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
  exact Nat.not_lt_of_ge (Nat.le_trans hN hp) h

theorem growth {J t : Nat} (ht : cutoff J<t) :
    204*J*t*2^(80*s*t) ≤ 2^((80*s+3)*(t-1)) := by
  have ht0 : 204*J≤t := by unfold cutoff at ht; omega
  have ht1 : 80*s+3≤t := by unfold cutoff at ht; omega
  have power : t ≤ 2^t := Nat.le_of_lt Nat.lt_two_pow_self
  have hb : t+t+80*s*t ≤ (80*s+3)*(t-1) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul]
    omega
  calc
    _ ≤ (2^t)*(2^t)*2^(80*s*t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans ht0 power) power)
    _ = 2^(t+t+80*s*t) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hb

theorem strictMargin :
    10000^2*(80*s+3)^2 < 25049^2*(1020*s^2) := by decide +kernel

theorem expGate (v : Nat) (hv : 0<v) :
    10000^2*((80*s+3)*v)^2 < 25049^2*(1020*s^2*v^2) := by
  rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right strictMargin (Nat.pow_pos hv)

theorem eventual {J : Nat} (hJ : 0<J) (family : Family J)
    (N : Nat) (large : cap (cutoff J)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N := by
  obtain ⟨t,G,_,hN,hprev,hi,hs,ha,hsize⟩ :=
    everyLength hJ family N (Nat.lt_of_le_of_lt (Nat.zero_le _) large)
  have ht := scaleLarge large hN
  have hv : 0<t-1 := by unfold cutoff at ht; omega
  refine ⟨1020*s^2*(t-1)^2,(80*s+3)*(t-1),G,?_,expGate (t-1) hv,hi,hs,ha,?_⟩
  · exact hprev.resolve_left (by omega)
  · exact Nat.le_trans hsize (Nat.mul_le_mul_right _ (growth ht))
end FoldBinary
#print axioms FoldBinary.scaleLarge
#print axioms FoldBinary.growth
#print axioms FoldBinary.strictMargin
#print axioms FoldBinary.expGate
#print axioms FoldBinary.eventual
