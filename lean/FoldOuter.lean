module
public import FoldPayCheck
public import FoldLocal
public import FoldAngle

@[expose] public section
namespace FoldOuter
open FoldTableBridge FoldChart FoldMass FoldRat FoldScale FoldGridSum FoldRows FoldBranch FoldSpline FoldBand FoldPayCheck

theorem g_mono {x y : Rat} (hx : -1/12 ≤ x) (h : x ≤ y) : G x ≤ G y := by
  have h0 : -11/20 ≤ ZL x := by unfold ZL; grind
  have h1 : ZL x ≤ ZL y := by unfold ZL; grind
  have h2 := (U1_rat_antideriv h0 h1).1
  have h3 := Rat.mul_nonneg (Rat.le_of_lt (P_rat_bounds h0).1) (show 0 ≤ ZL y - ZL x by grind)
  unfold G; grind

theorem r_dec {x y : Rat} (hl : 736/1000 ≤ x) (hu : y ≤ 754/1000) (h : x ≤ y) :
    R y ≤ R x := by
  have ha := g_mono (x:=j_c-2*g_c*(x-3/4)) (y:=j_c-2*g_c*(y-3/4))
    (by unfold j_c g_c; grind) (by unfold g_c; grind)
  have hb := g_mono (x:=H_c-2*b_c*(y-3/4)) (y:=H_c-2*b_c*(x-3/4))
    (by unfold H_c b_c; grind) (by unfold b_c; grind)
  unfold R lam; grind

theorem paidT : Paid dh FoldWitness.restricted (736/1000) R := by
  have he : 0 < eta := by unfold eta; grind
  apply bands_le _ _ R (by unfold dh; grind)
  · intro q hq
    rw [endT] at hq
    have hp := atR_spec (j:=31) (k:=938433405) (by decide +kernel)
    rw [show endR 31 = 754/1000 by decide +kernel] at hp
    exact Rat.le_trans (pay_nn _) (Rat.le_trans hp (r_dec (by grind) Rat.le_refl (by grind)))
  · intro j k hk q hq
    have hj : j < FoldWitness.restricted.length := by
      apply Classical.byContradiction
      intro hn
      rw [List.getElem?_eq_none (by omega)] at hk
      contradiction
    rw [FoldWitness.lenR] at hj
    have hu : (j:Rat) ≤ 31 := by exact_mod_cast (show j ≤ 31 by omega)
    have hl : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    apply Rat.le_trans (atR_spec hk)
    unfold dh at hq
    apply r_dec
    · grind
    · unfold endR dh; grind
    · unfold endR dh; grind

theorem restricted_row (q : Rat) (hq : 736/1000+eta < q ∧ q < 754/1000-eta) :
    Row (restricted P_rat q) (T q) := by
  have h : T q ≤ R q := paidT q (by rw [endT]; exact hq)
  intro a ha x
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.mul_pos bpos
    (by unfold lam; grind)))) (restrict_row q hq a ha x)

theorem split_large (y : Rat) :
    paidPiece P_rat ZL (-d1) (-d1) (486/1000) y +
    paidPiece P_rat ZH (-d1) (522/1000) (736/1000) y +
    T (liftFrom (-d1) y) + S (liftFrom (-d1) y) = enlarged P_rat T S y := by
  simp only [paidPiece,piece,enlarged,decide_eq_true_eq]
  have he : 0 < eta := by unfold eta; grind
  have hs := @S_zero (liftFrom (-d1) y)
  have ht := @T_zero (liftFrom (-d1) y)
  grind

theorem budget :
    lam*1 ≤ pay 3769531118 + pay 1666218619 +
      pay FoldWitness.restricted.sum * (dh-3*eta) + pay FoldWitness.angular.sum * (dr-3*eta) := by
  rw [FoldWitness.sumA,FoldWitness.sumR]
  decide +kernel

theorem outer : Row (enlarged P_rat T S) 1 := by
  have hl := direct (lo := -d1) (a := -d1) (b := 486/1000) (by decide +kernel)
    Rat.le_refl (by decide +kernel) (by decide +kernel)
  have hh := reflected (lo := -d1) (a := 522/1000) (b := 736/1000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht := band_lower (d:=dh) (by decide +kernel) FoldWitness.restricted (-d1) (736/1000)
    (by decide +kernel) (by rw [endT]; decide +kernel)
  have hs := band_lower (d:=dr) (by decide +kernel) FoldWitness.angular (-d1) (486/1000)
    (by decide +kernel) (by rw [endA]; decide +kernel)
  have h1 := hl.weaken direct_pay (g:=paidPiece P_rat ZL (-d1) (-d1) (486/1000)) (fun _ => Rat.le_refl)
  have h2 := hh.weaken high_pay (g:=paidPiece P_rat ZH (-d1) (522/1000) (736/1000)) (fun _ => Rat.le_refl)
  have h := ((h1.add h2).add ht).add hs
  apply (h.weaken Rat.le_refl _).row budget
  intro y
  rw [← split_large]
  exact Rat.le_refl

theorem rows (hs : FoldLocal.Seam S) : Rows P_rat D T S :=
  ⟨fun _ h => (P_rat_bounds h.1).2, P_rat_one_of_ge_p_star (by decide +kernel),
   FoldLocal.ordinary_row, forced, restricted_row, hs, outer⟩

end FoldOuter
#print axioms FoldOuter.restricted_row
#print axioms FoldOuter.split_large
#print axioms FoldOuter.budget
#print axioms FoldOuter.outer
#print axioms FoldOuter.rows