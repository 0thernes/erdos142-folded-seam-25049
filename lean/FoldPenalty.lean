module
public import FoldFinite

@[expose] public section
namespace FoldPenalty
open FoldTableOrd FoldChart FoldTable FoldTableBridge FoldSpline FoldBranch FoldMassFormula FoldProbe FoldPayCheck FoldRows FoldSeparation

def fine : Rat := 81/100000
def first : Rat := 192/100000
def middle : Rat := 61/10000
def last : Rat := 171/10000

theorem control (n d : Int) (x v : Rat) (h : point n d = x) (a b : Int)
    (hv : Represents (a,b) v) (hc : (probe tree n d).1 && rLt (probe tree n d).2.1 (a,b)) :
    P_rat x ≤ v := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  rw [← h]; exact Rat.le_of_lt ((tree_ok n d h1).1.lt hv h2)

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pre : P_rat (-17/60) ≤ 37/100 :=
  control (-17) 60 _ _ (by decide +kernel) 37 100
    ⟨by decide +kernel,by decide +kernel⟩ (by decide +kernel)

theorem post : P_rat (-1/3) ≤ 32/100 :=
  control (-1) 3 _ _ (by decide +kernel) 32 100
    ⟨by decide +kernel,by decide +kernel⟩ (by decide +kernel)

theorem flat_gap : 4*lam*(1-fine)/3 + 16*eta < raw (2/3) - raw (-1/3) :=
  diff_ok tree_ok (na:=-1) (da:=3) (nb:=2) (db:=3)
    (k:=(4*3629*99919*100000+16*18750,18750*10000000000))
    (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel,by decide +kernel⟩ (by decide +kernel)

theorem plain {x : Rat} (h : InStateI x) (ht : x < p_star) :
    P_rat x ≤ D (m_floor x) (C_cap x) := by
  have hh := FoldLocal.ord_residual_rat h ht
  unfold D lam eta; unfold lam at hh; grind

private theorem flat_arith {a b : Rat} (h : 4*lam*(1-fine)/3 + 16*eta < b-a) :
    1-fine ≤ ((3*b-a)/4 - a/2 - 12*eta)/lam := by unfold lam at *; grind

theorem all {x : Rat} (h : InStateI x) :
    P_rat x - fine ≤ D (m_floor x) (C_cap x) := by
  by_cases h0 : x < p_star
  · have hh := plain h h0
    unfold fine; grind
  · have he : m_floor x = 0 ∧ C_cap x = 3/4 := by
      unfold m_floor C_cap g_c b_c; unfold p_star at h0; grind
    rw [P_rat_one_of_ge_p_star (by grind),he.1,he.2]
    unfold D
    rw [both_mass (by grind) (by grind) (by grind),
        show ZH (3/4) = -1/3 by decide +kernel,show ZL 0 = -1/3 by decide +kernel]
    exact flat_arith flat_gap

theorem subtract {x M c p z : Rat} (hx : InStateI x) (hs : x < p_star)
    (hl : m_floor x ≤ M) (hu : M ≤ 11/240) (hm : ZL M ≤ z) (hz : P_rat z ≤ p)
    (he : p*(M-m_floor x) ≤ lam*c) :
    P_rat x - c ≤ D M (C_cap x) := by
  have h0 := plain hx hs
  have h1 := m_floor_ge hx
  have h2 : -11/20 ≤ ZL (m_floor x) := by unfold ZL; grind
  have h3 : ZL (m_floor x) ≤ ZL M := by unfold ZL; grind
  have h4 := (U1_rat_antideriv h2 h3).2
  have h5 := Rat.mul_le_mul_of_nonneg_right
    (Rat.le_trans (P_rat_mono (Rat.le_trans h2 h3) hm) hz) (show 0 ≤ ZL M-ZL (m_floor x) by grind)
  rw [show ZL M-ZL (m_floor x) = 2*(M-m_floor x) by unfold ZL; grind] at h4 h5
  have h6 : M ≤ C_cap x := by unfold C_cap b_c; unfold InStateI at hx; grind
  unfold D at h0 ⊢
  rw [separated h1 (m_floor_le hx) (Rat.le_trans hl h6)] at h0
  rw [separated (Rat.le_trans h1 hl) hu h6]
  unfold G lam at h0 ⊢; unfold lam at he; grind

end FoldPenalty
#print axioms FoldPenalty.pre
#print axioms FoldPenalty.post
#print axioms FoldPenalty.all
#print axioms FoldPenalty.subtract