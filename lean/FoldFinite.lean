module
public import FoldTile

@[expose] public section
namespace FoldFinite
open FoldChart FoldMass FoldRat FoldRows FoldBranch FoldAngle FoldRect FoldBand FoldTile FoldScale FoldTableBridge

theorem inside {d : Rat} (ks : List Nat) (l q : Rat) (hd : 0 ≤ d) (hn : bands d ks l q ≠ 0) :
    ∃ j k : Nat, ks[j]? = some k ∧ l+(j:Rat)*d+eta < q ∧ q < l+(j:Rat)*d+d-eta ∧
      bands d ks l q = pay k := by
  induction ks generalizing l with
  | nil => exact False.elim (hn rfl)
  | cons k ks ih =>
    have he : 0 < eta := by unfold eta; grind
    rw [bands] at hn ⊢
    unfold FoldDiscrepancy.window at hn ⊢
    split
    · rename_i h
      refine ⟨0,k,by simp,?_,?_,?_⟩
      · push_cast; grind
      · push_cast; grind
      · rw [outside d ks (l+d) q hd (by grind),Rat.mul_one,Rat.add_zero]
    · rename_i h
      rw [ite_eq_right h,Rat.mul_zero,Rat.zero_add] at hn
      obtain ⟨j,m,hj,h1,h2,h3⟩ := ih (l+d) hn
      refine ⟨j+1,m,by simpa using hj,?_,?_,?_⟩
      · push_cast; grind
      · push_cast; grind
      · rw [Rat.mul_zero,Rat.zero_add,h3]

def left (j : Nat) : Rat := -14/1000+(j:Rat)*dr

/-- This proposition contains only 2048 fixed finite rational sums. -/
def Certificate : Prop :=
  ∀ j k : Nat, FoldWitness.angular[j]? = some k → lam * pay k ≤ award (left j) (left j+dr)

theorem seam (h : Certificate) : FoldLocal.Seam S := by
  intro q hq
  by_cases hz : S q = 0
  · rw [hz]
    intro c hc z
    have h0 (i : Nat) (_ : i < B) : (0:Rat) ≤ angular D q (grid c z i) := by
      rw [sheet_formula]
      unfold sheetValue
      split <;> exact sheet_nn hq _ _
    have h1 := rtotal_mono (fun _ => 0) _ _ h0
    rw [rtotal_const,Rat.mul_zero] at h1
    rw [Rat.mul_zero]; exact h1
  · obtain ⟨j,k,hj,h1,h2,h3⟩ := inside FoldWitness.angular (486/1000) q (d:=dr)
      (by decide +kernel) hz
    have hu : j < FoldWitness.angular.length := by
      apply Classical.byContradiction; intro hn
      rw [List.getElem?_eq_none (by omega)] at hj; contradiction
    rw [FoldWitness.lenA] at hu
    have hj' : (j:Rat) ≤ 2047 := by exact_mod_cast (show j ≤ 2047 by omega)
    have hn : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    have dom : Domain (left j) (left j+dr) (q-1/2) := by
      unfold Domain left dr; unfold dr eta at h1 h2; grind
    unfold S; rw [h3]
    exact one_bin dom hq (h j k hj)

theorem rows (hc : Certificate) : Rows P_rat D T S := FoldOuter.rows (seam hc)
theorem family_of_certificate (hc : Certificate) : FoldEnvelope.Family J_budget :=
  FamilyJ.family_of_rows (rows hc)

open IntervalCut
theorem everyLength_of_certificate (hc : Certificate) (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N :=
  FamilyJ.everyLength_of_rows (rows hc) N hn

theorem eventual_of_certificate (hc : Certificate) (N : Nat)
    (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N :=
  FamilyJ.eventual_of_rows (rows hc) N large

end FoldFinite
#print axioms FoldFinite.seam
#print axioms FoldFinite.family_of_certificate
#print axioms FoldFinite.everyLength_of_certificate
#print axioms FoldFinite.eventual_of_certificate