module
public import FoldPieces
public import FoldCurve

@[expose] public section
namespace FoldIntegral
open FoldChart FoldBranch FoldMassFormula FoldTableBridge FoldSeparation FoldCharges FoldPenalty
open FoldRows (angular)
open FoldAngle FoldRect FoldTile FoldFunding FoldPieces FoldCurve FoldMass FoldScale
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def mass (r : Rat) := (m0 r+mh r+me r)+(m1 r+mh r)

theorem lower_mass {r : Rat} (hr : Valid r) : score r ≤ mass r := by
  have ho := cuts hr
  have h0 : seamX0 r 0 = a_c := by rw [pre_d ho.1]; grind
  have h1 : seamX0 r (d r) = xa r := pre_d (Rat.le_refl)
  have h2 : seamX0 r (seamL r) = seamXD r (seamL r) := post_d (by grind)
  have h3 : seamX1 0 = ap_c := by unfold seamX1; grind
  have h4 : seamY r (seamL r) = up r (seamL r) := pre_sw (by grind)
  have h5 : seamY r (sw r) = xb r := post_sw (Rat.le_refl)
  have h6 : seamY r (seamU r) = xc r := post_sw (by grind)
  have h7 : seamY r (endH r) = xd r := by
    rw [post_sw (by grind : sw r ≤ endH r)]
    unfold xd xc endH down P_star; grind
  have h8 : -11/20 ≤ seamXD r (seamL r) := by rw [← h2]; exact (ranges hr (by grind) Rat.le_refl).1.1
  have h9 : -11/20 ≤ seamX1 (seamL r) := (ranges hr (by grind) Rat.le_refl).2.1.1
  have h10 : -11/20 ≤ up r (seamL r) := by rw [← h4]; exact (high_range hr Rat.le_refl (by grind)).1
  have hc := constant h8
  have hc' := constant h9
  have hc'' := constant h10
  have h11 : 2*seamU r = 1+seamL r := by unfold seamU; grind
  simp only [mass,m0,m1,mh,me,fee,lowX,Bool.false_eq_true,↓reduceIte,h0,h1,h2,h3,h4,h5,h6,h7]
  unfold score linear fine
  generalize raw = f at hc hc' hc'' ⊢
  grind

private theorem join_masks {a b x y v : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ 1/2) (_hb : 1/2 ≤ b) :
    (if 0 < v ∧ v < a then x else 0) + (if 1/2 < v ∧ v < b then y else 0) ≤
      if v < 1/2 then x else y := by grind

theorem sheet_lower {q r : Rat} (hq : Active q) (he : r=q-1/2) :
    Lower (fun y => sheetValue D r (liftFrom 0 y)) (score r) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  have h0 := ((low_true hq he).join (high_both hq he true) hq (by grind) (by grind)).join
      (extra hq he) hq (by grind) (by grind)
  have h1 := (low_false hq he).join (high_both hq he false) hq (by grind) (by grind)
  unfold Segment Funds at h0 h1
  have hm := lower_mass hr
  unfold mass at hm
  have h12 := h0.add h1
  refine h12.weaken hm ?_
  intro y
  unfold mask sheet sheetValue
  rw [show pos true 0 = 0 by decide +kernel,show pos false 0 = 1/2 by decide +kernel,
      show offset true = 0 by rfl,show offset false = 1 by rfl,sub0,he]
  apply join_masks (sheet_nn hq _ _) (sheet_nn hq _ _)
  all_goals unfold pos offset; simp only [Bool.false_eq_true,↓reduceIte]; grind

theorem angular_row {q w : Rat} (hq : Active q) (hw : lam*w ≤ score (q-1/2)) :
    Row (angular D q) w := by
  have hr := (sheet_lower hq rfl).row hw
  intro a ha x
  have eq (i : Nat) : angular D q (grid a x i) =
      sheetValue D (q-1/2) (liftFrom 0 (grid a (x-origin (q-1/2)) i)) := by
    rw [sheet_formula]
    unfold unfolded grid liftFrom
    rw [Rat.zero_add,sub0]; congr 2; grind
  simp only [eq]; exact hr a ha _

end FoldIntegral
#print axioms FoldIntegral.lower_mass
#print axioms FoldIntegral.sheet_lower
#print axioms FoldIntegral.angular_row