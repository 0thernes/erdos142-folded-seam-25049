module
public import FoldFunding

@[expose] public section
namespace FoldCurve
open FoldChart FoldBranch FoldMassFormula FoldTableBridge
open FoldSpline (P_rat_bounds P_rat_one_of_ge_p_star)
open FoldSeparation FoldCharges FoldPenalty FoldConcave
set_option maxHeartbeats 900000

def xa (r : Rat) := a_c+2*d r
def xb (r : Rat) := down (sw r)
def xc (r : Rat) := down (seamU r)
def xd (r : Rat) := max (xc r) (-47/180)
def linear (r : Rat) :=
  seamXD r (seamL r) + up r (seamL r) + seamX1 (seamL r)/2 -
  first*d r - middle*(t r-d r) - last*(seamL r-t r) - fine*(1-t r)
def score (r : Rat) :=
  (4*linear r + 10*(raw (43/100)-43/100) - 2*raw a_c - 2*raw ap_c -
    2*raw (xa r) - 2*raw (xb r) - raw (xc r) - raw (xd r) - 264*eta)/8

theorem constant {x : Rat} (h : -11/20 ≤ x) : raw (43/100)-43/100+x ≤ raw x := by
  have hh : P_rat (43/100) = 1 := P_rat_one_of_ge_p_star (by decide +kernel)
  have h0 := support (x:=43/100) (by decide +kernel) h
  rw [hh] at h0
  grind

theorem range {r : Rat} (hr : Valid r) :
    -11/20 ≤ xa r ∧ -11/20 ≤ xb r ∧ -11/20 ≤ xc r ∧ -11/20 ≤ xd r := by
  simp only [FoldCharges.Valid,xa,xb,xc,xd,d,sw,a_c,down,seamU,seamL,L0,b_c,g_c] at *
  grind

theorem fourth (r : Rat) : ∃ k : Rat, ∀ y, k*(y-r) ≤ xd y - xd r := by
  by_cases h : xc r ≤ -47/180
  · refine ⟨0,?_⟩; intro y; unfold xd; grind
  · refine ⟨65/12,?_⟩; intro y
    have hh : xc y - xc r = 65/12*(y-r) := by unfold xc down seamU seamL L0 b_c g_c; grind
    unfold xd; grind

theorem support4 {r : Rat} (hr : Valid r) :
    ∃ k : Rat, ∀ y, Valid y → k*(y-r) ≤ raw (xd y)-raw (xd r) := by
  obtain ⟨k,hk⟩ := fourth r
  refine ⟨P_rat (xd r)*k,?_⟩
  intro y hy
  have h0 := (range hr).2.2.2
  rw [Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (hk y) (Rat.le_of_lt (P_rat_bounds h0).1))
    (support h0 (range hy).2.2.2)

def linSlope := linear 1-linear 0
theorem lin (r y : Rat) : linear y-linear r = linSlope*(y-r) := by
  unfold linSlope linear seamXD x0 up seamX1 ap_c seamL L0 b_c g_c first middle last fine t d
  grind

theorem supports {r : Rat} (hr : Valid r) :
    ∃ m : Rat, ∀ y, Valid y → score y ≤ score r + m*(y-r) := by
  obtain ⟨k,hk⟩ := support4 hr
  refine ⟨(4*linSlope-2*(P_rat (xa r)*(19/4))-2*(P_rat (xb r)*(-19/2))-
    P_rat (xc r)*(65/12)-k)/8,?_⟩
  intro y hy
  have ha := affine_support (f:=xa) (k:=19/4) (range hr).1 (range hy).1
    (by unfold xa d; grind)
  have hb := affine_support (f:=xb) (k:=-19/2) (range hr).2.1 (range hy).2.1
    (by unfold xb down sw; grind)
  have hc := affine_support (f:=xc) (k:=65/12) (range hr).2.2.1 (range hy).2.2.1
    (by unfold xc down seamU seamL L0 b_c g_c; grind)
  have hd := hk y hy
  have he := lin r y
  unfold score
  grind

theorem between {r l h u : Rat} (hr : Valid r) (hl : Valid l) (hh : Valid h)
    (ha : l ≤ r) (hb : r ≤ h) (hx : u ≤ score l) (hy : u ≤ score h) : u ≤ score r := by
  obtain ⟨m,hm⟩ := supports hr
  have h1 := hm l hl
  have h2 := hm h hh
  by_cases h0 : 0 ≤ m
  · have hn := Rat.mul_nonneg h0 (show 0 ≤ r-l by grind); grind
  · have hn := Rat.mul_nonneg (show 0 ≤ -m by grind) (show 0 ≤ h-r by grind); grind

end FoldCurve
#print axioms FoldCurve.between