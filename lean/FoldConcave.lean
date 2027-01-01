module
public import FoldMassFormula

@[expose] public section
namespace FoldConcave
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup FoldProbe FoldChart FoldCell FoldBranch FoldMassFormula

theorem support {x y : Rat} (hx : -11/20 ≤ x) (hy : -11/20 ≤ y) :
    P_rat x * (y-x) ≤ raw y - raw x := by
  rw [← Xmin] at hx hy
  by_cases h : x ≤ y
  · exact (spline.secant _ _ hx h).2.1
  · have hr : raw x - raw y ≤ P_rat x * (x-y) := (spline.secant _ _ hy (by grind)).2.2
    grind

def da : Reg → Rat
  | .neg => 19/16
  | .first | .second => -19/8
  | .flat => 0
def dw : Reg → Rat
  | .neg | .first => -1/6
  | .second => 19/16
  | .flat => 0

theorem range {r : Reg} {t : Rat} (h : Region r t) : -11/20 ≤ A r t ∧ -11/20 ≤ W r t := by
  cases r <;> simp only [Region,A,W] at * <;> grind

theorem affine_support {f : Rat → Rat} {p t k : Rat}
    (hp : -11/20 ≤ f p) (ht : -11/20 ≤ f t) (e : f t - f p = k*(t-p)) :
    P_rat (f p) * k * (t-p) ≤ raw (f t) - raw (f p) := by
  have h := support hp ht
  rw [e,← Rat.mul_assoc] at h
  exact h

def slope (r : Reg) (a p : Rat) :=
  match r with
  | .neg => 19/32 * P_rat (A r a) - (P_rat (W r p)*dw r)/2
  | _ => -(P_rat (A r p)*da r)/4 - (P_rat (W r p)*dw r)/2

private theorem poslinear {wa aa x y u v c m : Rat}
    (h : wa*m ≤ y-x) (h' : aa*m ≤ v-u) :
    (3*c-v)/4-y/2 ≤ (3*c-u)/4-x/2 + (-aa/4-wa/2)*m := by grind

theorem linear_bound {r : Reg} {a p t : Rat} (ha : Region r a) (hp : Region r p) (ht : Region r t) :
    L evalRawRat r a t ≤ L evalRawRat r p p + slope r a p * (t-p) := by
  have hw := affine_support (f:=W r) (k:=dw r) (range hp).2 (range ht).2
    (by cases r <;> simp only [W,dw] <;> grind)
  by_cases hn : r = .neg
  · subst r
    have h := affine_support (f:=A .neg) (k:=19/16) (range ha).1 (range hp).1
      (by unfold A; grind)
    unfold raw P_rat at hw h
    simp only [L, slope, P_rat]
    grind
  · have h := affine_support (f:=A r) (k:=da r) (range hp).1 (range ht).1
      (by cases r <;> simp only [A,da] <;> grind)
    unfold raw P_rat at hw h
    cases r <;> first | contradiction | exact poslinear hw h

def gradient (s : Seg) : Rat :=
  ((s.z1-s.z0:Int):Rat)*(E_tick:Rat)/((s.x1-s.x0:Int):Rat)/(V_unit:Rat)

theorem line (s : Seg) (x : Rat) :
    evalSegRat x 0 s = Z s.z0 + gradient s * (x - X s.x0) := by
  simp only [evalSegRat,show (0 == 0) = true from rfl,↓reduceIte]
  have hn := Rat.ne_of_gt E_tick_pos
  unfold Z gradient X
  split
  · rename_i h
    have eq : x = (s.x0:Rat)/(E_tick:Rat) := by grind
    rw [eq,Rat.sub_self, Rat.mul_zero, Rat.add_zero]
  · grind

theorem line_right {s : Seg} (h : s.x0 < s.x1) :
    Z s.z1 = Z s.z0 + gradient s * (X s.x1-X s.x0) := by
  have hd : (0:Rat) < ((s.x1-s.x0:Int):Rat) := by exact_mod_cast (show (0:Int)<s.x1-s.x0 by omega)
  have hn := Rat.ne_of_gt E_tick_pos
  unfold Z gradient X
  have heq : ((s.x1:Rat)/(E_tick:Rat) - (s.x0:Rat)/(E_tick:Rat)) =
      ((s.x1-s.x0:Int):Rat)/(E_tick:Rat) := by push_cast; grind
  rw [heq, Rat.intCast_sub s.z1 s.z0]
  grind

theorem straddle {lo hi p k u r : Rat} (hl : lo ≤ p) (hr : p ≤ hi)
    (h1 : u < r + k*(lo-p)) (h2 : u < r + k*(hi-p)) : u < r := by
  by_cases h : 0 ≤ k
  · have := Rat.mul_le_mul_of_nonneg_left (by grind : lo-p ≤ 0) h
    grind
  · have := Rat.mul_le_mul_of_nonneg_right (by grind : k ≤ 0) (by grind : 0 ≤ hi-p)
    grind

theorem interior {s : Seg} {p : Rat} (h : Fits s p) (hs : Has buildBlocks.1 s)
    (he : Endpoints evalRawRat s) :
    1/1000000 < ordinaryMass (m_floor p) (C_cap p) - lam*P_rat p := by
  obtain ⟨r,ha,hl,hr⟩ := he
  have xlt : X s.x0 < X s.x1 := by obtain ⟨_,_⟩ := h; grind
  have hx : s.x0 < s.x1 := by
    apply Classical.byContradiction
    intro hle
    have := Xle (by omega : s.x1 ≤ s.x0); grind
  have low := (lookup_cover.inside s hs).1
  have h0 := permitted ha low Rat.le_refl (Rat.le_of_lt xlt)
  have h1 := permitted ha low (Rat.le_of_lt xlt) Rat.le_refl
  have hp := permitted ha low h.1 (Rat.le_of_lt h.2)
  have pl : P_rat p = Z s.z0 + gradient s * (p-X s.x0) :=
    (lookup_cover.valid s hs p h 0).trans (line s p)
  have pr := line_right hx
  have lt := linear_bound h0 hp h0
  have rt := linear_bound h0 hp h1
  unfold Pass at hl hr
  rw [formula hp]
  apply straddle (k := slope r (X s.x0) p - lam*gradient s) h.1 (Rat.le_of_lt h.2)
  · rw [pl]; unfold lam at *; grind
  · rw [pl]; rw [pr] at hr; unfold lam at *; grind

end FoldConcave
#print axioms FoldConcave.interior
