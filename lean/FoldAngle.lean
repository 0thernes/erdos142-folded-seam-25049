module
public import FoldSeparation
public import FoldGridSum

@[expose] public section
namespace FoldAngle
open FoldChart FoldRows FoldRat FoldGridSum FoldMass FoldScale FoldBranch FoldSeparation

theorem sub0 (x : Rat) : x-0=x := by grind

def origin (r : Rat) := B_c - 2*A_c - j_c + b_c*r - beta1*(2/3+2*r)
def unfolded (r y : Rat) := frac (y-origin r)

theorem double (r y : Rat) : angle r y = frac (2 * unfolded r y) := by
  have eq : seamC r - (-2*y+1/2+beta1*(2/3-4*r)) = 2*(y-origin r) := by
    unfold origin seamC c0 B_c A_c j_c beta1; grind
  have h : 2*(y-origin r) = 2*unfolded r y + ((2*(y-origin r).floor:Int):Rat) := by
    unfold unfolded frac; push_cast; grind
  unfold angle liftFrom
  rw [Rat.zero_add,sub0,eq,h,frac_add_int]

theorem on_sheet {r y : Rat} {e : Int} (h : angle r y = 2*unfolded r y - (e:Rat)) :
    isSheetZero r y (angle r y) = decide (frac ((e:Rat)/2) = 0) := by
  have eq : y + beta1*(2/3+2*r) - (B_c - 2*A_c - j_c + b_c*r + angle r y/2) =
      (e:Rat)/2 + ((y-origin r).floor:Rat) := by
    rw [h]
    unfold unfolded frac origin; grind
  unfold isSheetZero
  dsimp only
  simp only [eq,frac_add_int]

theorem sheets (r y : Rat) :
    (unfolded r y < 1/2 ∧ angle r y = 2 * unfolded r y ∧ isSheetZero r y (angle r y) = true) ∨
    (1/2 ≤ unfolded r y ∧ angle r y = 2 * unfolded r y - 1 ∧ isSheetZero r y (angle r y) = false) := by
  have h0 : 0 ≤ unfolded r y := frac_nonneg _
  have h1 : unfolded r y < 1 := frac_lt_one _
  by_cases ht : unfolded r y < 1/2
  · have e : angle r y = 2 * unfolded r y := by
      rw [double,frac_eq_self (by grind) (by grind)]
    have hs := on_sheet (r:=r) (y:=y) (e:=0) (by grind)
    exact Or.inl ⟨ht,e,hs.trans (by decide +kernel)⟩
  · have e : angle r y = 2 * unfolded r y - 1 := by
      have he : 2 * unfolded r y = (2 * unfolded r y-1) + ((1:Int):Rat) := by grind
      conv => lhs; rw [double,he,frac_add_int,frac_eq_self (by grind) (by grind)]
    have hs := on_sheet (r:=r) (y:=y) (e:=1) (by grind)
    exact Or.inr ⟨by grind,e,hs.trans (by decide +kernel)⟩

def singleSheet (D : Rat → Rat → Rat) (r u : Rat) (zero : Bool) : Rat :=
  if decide (eta < u ∧ u < seamL r-eta) then
    D (lowM r u) (if zero then C_cap (seamX0 r u) else C_cap (seamX1 u))
  else if decide (seamL r+eta < u ∧ u < seamU r-eta) then
    if (if zero then decide (u < P_star-eta ∨ P_star+eta < u) else decide (u < P_star-eta)) then
      D (m_floor (seamY r u)) (C_cap (seamY r u))
    else 0
  else 0

def sheetValue (D : Rat → Rat → Rat) (r v : Rat) : Rat :=
  if v < 1/2 then singleSheet D r (2*v) true else singleSheet D r (2*v-1) false

theorem sheet_formula (D : Rat → Rat → Rat) (q y : Rat) :
    angular D q y = sheetValue D (q-1/2) (unfolded (q-1/2) y) := by
  unfold angular sheetValue singleSheet lowC sheet
  dsimp only
  rcases sheets (q-1/2) y with ⟨h,e,hs⟩|⟨h,e,hs⟩
  · rw [hs,e,ite_eq_left h] <;> rfl
  · rw [hs,e,ite_eq_right (Rat.not_lt.mpr h)] <;> rfl

theorem angular_grid (D : Rat → Rat → Rat) (q a z : Rat) (ha : Scale a) :
    ∃ u : Rat, 0 ≤ u ∧ u < 1 ∧
    rtotal (fun j => angular D q (grid a z j)) B =
      rtotal (fun j => sheetValue D (q-1/2) (node 0 u j)) B := by
  have eq (j : Nat) : angular D q (grid a z j) =
      sheetValue D (q-1/2) (liftFrom 0 (grid a (z-origin (q-1/2)) j)) := by
    rw [sheet_formula]
    have h : unfolded (q-1/2) (grid a z j) = liftFrom 0 (grid a (z-origin (q-1/2)) j) := by
      unfold unfolded grid liftFrom
      rw [Rat.zero_add,sub0]
      congr 1; grind
    rw [h]
  simp only [eq]
  exact sorted _ _ _ _ ha

end FoldAngle
#print axioms FoldAngle.sheets
#print axioms FoldAngle.angular_grid
