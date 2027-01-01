module
public import FoldOuter

@[expose] public section
namespace FoldMonotone
open FoldChart FoldBranch FoldOuter FoldSeparation FoldSpline FoldTableBridge FoldRows

theorem h_mono {x y : Rat} (h : x ≤ y) (hy : y ≤ 3/4) : H x ≤ H y := by
  have h0 : -11/20 ≤ ZH y := by unfold ZH; grind
  have h1 : ZH y ≤ ZH x := by unfold ZH; grind
  have h2 := (U1_rat_antideriv h0 h1).1
  have h3 := Rat.mul_nonneg (Rat.le_of_lt (P_rat_bounds h0).1) (show 0 ≤ ZH x - ZH y by grind)
  unfold H; grind

theorem f_mono {x y : Rat} (hx : -1/12 ≤ x) (h : x ≤ y) (hy : y ≤ 3/4) : F x ≤ F y := by
  unfold F
  split
  · rename_i h1
    split
    · exact g_mono hx h
    · have h2 := g_mono hx h1
      rw [strip (q:=1/2) (by grind) (by grind)] at h2
      have h3 := h_mono (x:=1/2) (by grind) hy
      grind
  · split
    · grind
    · have h3 := h_mono h hy; grind

theorem floor_gap {M : Rat} (hl : -1/12 ≤ M) :
    12*eta ≤ G (M+1/10) - G M := by
  have h0 : -11/20 ≤ ZL M := by unfold ZL; grind
  have h1 : ZL M ≤ ZL (M+1/10) := by unfold ZL; grind
  have h2 := (U1_rat_antideriv h0 h1).1
  have h3 : 1/10 ≤ P_rat (ZL M) :=
    Rat.le_trans (by decide +kernel : 1/10 ≤ Z 11958508214)
      (spline.bounds _ (by rw [Xmin]; exact h0)).1
  rw [show ZL (M+1/10) - ZL M = 1/5 by unfold ZL; grind] at h2
  unfold G eta; grind

theorem nonneg {M C : Rat} (hl : -1/12 ≤ M) (hu : M ≤ 11/240) (hc : 17/100 ≤ C)
    (hc' : C ≤ 3/4) : 0 ≤ D M C := by
  have h0 := floor_gap hl
  have h1 := f_mono (x:=M+1/10) (by grind) (by grind) hc'
  have eq : F (M+1/10) = G (M+1/10) := by unfold F; split <;> grind
  rw [eq] at h1
  unfold D lam
  rw [separated hl hu (by grind)]; grind

theorem smaller {M C m c : Rat} (hl : -1/12 ≤ M) (hu : M ≤ 11/240)
    (hc : 17/100 ≤ C) (hc' : C ≤ 3/4) (hm : M ≤ m) (hm' : m ≤ 11/240)
    (h1 : 17/100 ≤ c) (h2 : c ≤ C) :
    max 0 (D m c) ≤ D M C := by
  have hn := nonneg hl hu hc hc'
  have h3 := g_mono hl hm
  have h4 := f_mono (by grind) h2 hc'
  unfold D lam at hn ⊢
  rw [separated hl hu (by grind)] at hn ⊢
  rw [separated (Rat.le_trans hl hm) hm' (by grind)]
  grind

def highM (a b : Rat) := max (-a/12) (min (19*b/32-1/4) 0)

theorem bounded {a b x : Rat} (h : a ≤ x) (h' : x ≤ b) : m_floor x ≤ highM a b := by
  unfold highM m_floor g_c b_c; grind

theorem lower {a b x : Rat} (h : a ≤ x) (h' : x ≤ b) (ha : -11/20 ≤ a) (hx : x ≤ 1) :
    max 0 (D (highM a b) (C_cap a)) ≤ D (m_floor x) (C_cap x) := by
  have hb := bounded h h'
  apply smaller _ _ _ (C_cap_le _) hb
  all_goals simp only [highM,m_floor,g_c,C_cap,b_c] at * <;> grind

end FoldMonotone
#print axioms FoldMonotone.nonneg
#print axioms FoldMonotone.smaller
#print axioms FoldMonotone.lower