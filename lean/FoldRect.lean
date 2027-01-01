module
public import FoldMonotone

@[expose] public section
namespace FoldRect
open FoldChart FoldBranch FoldMonotone FoldAngle FoldRows FoldBand

def loCash (l a b : Rat) (zero : Bool) : Rat :=
  max 0 (D (highM (seamX0 l a) (seamX1 b))
     (C_cap (if zero then seamX0 l a else seamX1 a)))

def hiCash (l h a b : Rat) : Rat :=
  max 0 (D (highM (seamY h b) (seamY l a)) (C_cap (seamY h b)))

def cash (l h a b : Rat) (zero : Bool) : Rat :=
  if eta < a ∧ b < seamL h-eta then loCash l a b zero
  else if seamL l+eta < a ∧ b < seamU h-eta then
    if (if zero then (b < P_star-eta ∨ P_star+eta < a) else b < P_star-eta) then
      hiCash l h a b
    else 0
  else 0

theorem cash_nn (l h a b : Rat) (z : Bool) : 0 ≤ cash l h a b z := by
  unfold cash loCash hiCash; split <;> first | grind | split <;> grind

def Domain (l h r : Rat) : Prop := -14/1000 ≤ l ∧ l ≤ r ∧ r ≤ h ∧ h ≤ 22/1000

theorem sheet_nn {q : Rat} (hq : 486/1000+eta < q ∧ q < 522/1000-eta)
    (u : Rat) (z : Bool) : 0 ≤ singleSheet D (q-1/2) u z := by
  unfold singleSheet
  split
  · rename_i h
    have hu := of_decide_eq_true h
    obtain ⟨_,_,hl,hr⟩ := seam_low_range hq hu
    apply nonneg hl hr
    · simp only [C_cap,b_c,seamX0,seamXD,seamX1,x0,a_c,ap_c,eta] at *
      split <;> grind
    · split <;> exact C_cap_le _
  · split
    · rename_i h
      have hh := (seam_high_range hq (of_decide_eq_true h)).2.2
      have hnn := nonneg (m_floor_ge hh) (m_floor_le hh)
        (show 17/100 ≤ C_cap (seamY (q-1/2) u) by unfold C_cap b_c; unfold InStateI at hh; grind)
        (C_cap_le _)
      grind
    · exact Rat.le_refl

theorem low_bound {l h r a b u : Rat} (d : Domain l h r)
    (ha : a ≤ u) (hb : u ≤ b) (hl : eta < a ∧ b < seamL h-eta) (z : Bool) :
    loCash l a b z ≤ D (lowM r u) (if z then C_cap (seamX0 r u) else C_cap (seamX1 u)) := by
  have h1 : -11/20 ≤ seamX0 l a ∧ seamX0 l a ≤ seamX0 r u ∧
      seamX0 r u ≤ seamX1 u ∧ seamX1 a ≤ seamX1 u ∧ seamX1 u ≤ seamX1 b ∧
      seamX1 b ≤ 1 ∧ seamX0 l a ≤ seamX1 a := by
    simp only [Domain,seamX0,seamXD,seamX1,x0,a_c,ap_c,b_c,g_c,L0,seamL,eta] at *
    grind
  have hm : lowM r u ≤ highM (seamX0 l a) (seamX1 b) := by
    have h0 := bounded h1.2.1 (show seamX0 r u ≤ seamX1 b by grind)
    have h2 := bounded (show seamX0 l a ≤ seamX1 u by grind) h1.2.2.2.2.1
    unfold lowM; grind
  have hle : -1/12 ≤ lowM r u ∧ lowM r u ≤ 11/240 ∧ highM (seamX0 l a) (seamX1 b) ≤ 11/240 := by
    unfold lowM m_floor g_c b_c highM; grind
  unfold loCash
  apply smaller hle.1 hle.2.1 _ _ hm hle.2.2
  all_goals cases z <;> simp only [C_cap,b_c,Bool.false_eq_true,↓reduceIte] <;> grind

theorem high_bound {l h r a b u : Rat} (d : Domain l h r)
    (ha : a ≤ u) (hb : u ≤ b) (hh : seamL l+eta < a ∧ b < seamU h-eta) :
    hiCash l h a b ≤ D (m_floor (seamY r u)) (C_cap (seamY r u)) := by
  apply lower
  all_goals
    simp only [Domain,seamY,seamYV,seamC,c0,a_c,ap_c,b_c,g_c,L0,seamU,seamL,eta] at *
    grind

theorem cash_bound {l h q a b u : Rat} (d : Domain l h (q-1/2))
    (hq : 486/1000+eta < q ∧ q < 522/1000-eta) (ha : a < u) (hb : u < b) (z : Bool) :
    cash l h a b z ≤ singleSheet D (q-1/2) u z := by
  have hL : seamL h ≤ seamL (q-1/2) ∧ seamL (q-1/2) ≤ seamL l ∧ seamU h ≤ seamU (q-1/2) := by
    unfold Domain at d; unfold seamU seamL L0 b_c g_c; grind
  have he : 0 < eta := by unfold eta; grind
  unfold cash
  split
  · rename_i hl
    have hn : eta < u ∧ u < seamL (q-1/2)-eta := by grind
    unfold singleSheet
    rw [decide_eq_true hn,ite_eq_left rfl]
    exact low_bound d (Rat.le_of_lt ha) (Rat.le_of_lt hb) hl z
  · split
    · rename_i hh
      by_cases hs : (if z then (b < P_star-eta ∨ P_star+eta < a) else b < P_star-eta)
      · rw [ite_eq_left hs]
        have hn : ¬(eta < u ∧ u < seamL (q-1/2)-eta) := by grind
        have ht : seamL (q-1/2)+eta < u ∧ u < seamU (q-1/2)-eta := by grind
        have hz : (if z then decide (u < P_star-eta ∨ P_star+eta < u) else decide (u < P_star-eta)) = true := by
          cases z <;> simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at * <;> grind
        simp only [singleSheet,decide_eq_false hn,decide_eq_true ht,hz,Bool.false_eq_true,↓reduceIte]
        exact high_bound d (Rat.le_of_lt ha) (Rat.le_of_lt hb) hh
      · rw [ite_eq_right hs]; exact sheet_nn hq _ _
    · exact sheet_nn hq _ _

end FoldRect
#print axioms FoldRect.sheet_nn
#print axioms FoldRect.cash_bound