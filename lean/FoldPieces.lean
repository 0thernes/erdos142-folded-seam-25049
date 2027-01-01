module
public import FoldFunding

@[expose] public section
namespace FoldPieces
open FoldChart FoldRows FoldTableBridge FoldBranch FoldSeparation FoldPenalty FoldAngle FoldCharges FoldFunding
set_option maxHeartbeats 220000

theorem valid {q : Rat} (h : Active q) : Valid (q-1/2) := by
  unfold Active eta at h; unfold Valid; grind

def lowX (z : Bool) (r u : Rat) := if z then seamX0 r u else seamX1 u

theorem lo {q r a b k c : Rat} {z : Bool} (hq : Active q) (he : r = q-1/2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ seamL r) (hk : slopeOK k) (hc : 0 ≤ c ∧ c ≤ 1/10)
    (hd : ∀ i j, a ≤ i → i ≤ j → j ≤ b → lowX z r j - lowX z r i = k*(j-i))
    (pay : ∀ u, a ≤ u → u ≤ b → P_rat (lowX z r u) - c ≤ D (lowM r u) (C_cap (lowX z r u))) :
    Segment q z a b (fee (lowX z r) a b k c) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  refine fund (x:=lowX z r) hq ha hab (by grind) hk hc ?_ hd ?_
  · intro u hu hu'
    have h0 := ranges hr (Rat.le_trans ha hu) (Rat.le_trans hu' hb)
    unfold lowX; split; exact h0.1.1; exact h0.2.1.1
  · intro u hu hu'
    have h0 : eta < u ∧ u < seamL r -eta := by grind
    have ep : 0 < eta := by unfold eta; grind
    have hp := pay u (by grind) (by grind)
    rw [← he]; unfold singleSheet
    rw [decide_eq_true h0,ite_eq_left rfl]
    cases z <;> exact hp

theorem hi {q r a b k : Rat} {z : Bool} (hq : Active q) (he : r = q-1/2)
    (ha : seamL r ≤ a) (hab : a ≤ b) (hb : b ≤ seamU r) (hk : slopeOK k)
    (hd : ∀ i j, a ≤ i → i ≤ j → j ≤ b → seamY r j - seamY r i = k*(j-i))
    (hs : b ≤ P_star ∨ (z = true ∧ (P_star ≤ a ∨ a = b))) :
    Segment q z a b (fee (seamY r) a b k fine) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  refine fund (x:=seamY r) hq (by grind) hab (by grind) hk (by unfold fine; grind) ?_ hd ?_
  · intro u hu hu'; exact (high_range hr (Rat.le_trans ha hu) (Rat.le_trans hu' hb)).1
  · intro u hu hu'
    have hp : 0 < eta := by unfold eta; grind
    have h0 : ¬ (eta < u ∧ u < seamL r-eta) := by grind
    have h1 : seamL r+eta < u ∧ u < seamU r-eta := by grind
    have h2 : (if z then decide (u < P_star-eta ∨ P_star+eta < u) else decide (u < P_star-eta)) = true := by
      cases z <;> simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at * <;> grind
    simp only [← he,singleSheet,decide_eq_false h0,decide_eq_true h1,Bool.false_eq_true,↓reduceIte,h2]
    exact FoldPenalty.all (high_range hr (by grind) (by grind))

theorem pre_d {r u : Rat} (h : u ≤ d r) : seamX0 r u = a_c+2*u := by rw [low_piece,ite_eq_left h]
theorem post_d {r u : Rat} (h : d r ≤ u) : seamX0 r u = seamXD r u := by
  unfold seamX0 seamXD x0 a_c b_c; unfold d at h; grind
theorem pre_sw {r u : Rat} (h : u ≤ sw r) : seamY r u = up r u := by rw [high_piece,ite_eq_left h]; rfl
theorem post_sw {r u : Rat} (h : sw r ≤ u) : seamY r u = down u := by
  rw [high_piece]; unfold down; unfold sw at *; grind

def m0 (r : Rat) :=
  fee (lowX true r) 0 (d r) 2 0 + fee (lowX true r) (d r) (t r) 1 0 +
  fee (lowX true r) (t r) (seamL r) 1 last
def m1 (r : Rat) :=
  fee (lowX false r) 0 (d r) 2 first + fee (lowX false r) (d r) (t r) 2 middle +
  fee (lowX false r) (t r) (seamL r) 2 fine
def mh (r : Rat) :=
  fee (seamY r) (seamL r) (sw r) (-2) fine + fee (seamY r) (sw r) (endH r) (-4) fine
def me (r : Rat) := fee (seamY r) (endH r) (seamU r) (-4) fine

theorem low_true {q r : Rat} (hq : Active q) (he : r = q-1/2) :
    Segment q true 0 (seamL r) (m0 r) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  have p1 := lo (z:=true) (k:=2) (c:=0) (b:=d r) hq he (a:=0) (by grind) ho.1 (by grind)
    (by unfold slopeOK; grind) (by grind)
    (by intro i j hi hij hj; change seamX0 r j - seamX0 r i = _
        rw [pre_d hj,pre_d (Rat.le_trans hij hj)]; grind)
    (fun u h h' => low0 hr h (by grind))
  have p2 := lo (z:=true) (k:=1) (c:=0) hq he ho.1 ho.2.1 (by grind)
    (by unfold slopeOK; grind) (by grind)
    (by intro i j hi hij hj; change seamX0 r j - seamX0 r i = _
        rw [post_d (Rat.le_trans hi hij),post_d hi]; unfold seamXD; grind)
    (fun u h h' => low0 hr (by grind) h')
  have p3 := lo (z:=true) (k:=1) (c:=last) hq he (by grind) ho.2.2.1 Rat.le_refl
    (by unfold slopeOK; grind) (by unfold last; grind)
    (by intro i j hi hij hj; change seamX0 r j - seamX0 r i = _
        rw [post_d (by grind : d r ≤ j),post_d (by grind : d r ≤ i)]; unfold seamXD; grind)
    (fun u h h' => charge_last hr h h')
  exact (p1.join p2 hq ho.1 ho.2.1).join p3 hq (by grind) ho.2.2.1

theorem low_false {q r : Rat} (hq : Active q) (he : r = q-1/2) :
    Segment q false 0 (seamL r) (m1 r) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  have hd (i j : Rat) : lowX false r j - lowX false r i = 2*(j-i) := by
    change seamX1 j - seamX1 i = _; unfold seamX1; grind
  have hk : slopeOK 2 := by unfold slopeOK; grind
  have p1 := lo (z:=false) (c:=first) hq he (a:=0) Rat.le_refl ho.1 (by grind)
    hk (by unfold first; grind) (fun i j _ _ _ => hd i j) (fun u h h' => charge_first hr h h')
  have p2 := lo (z:=false) (c:=middle) hq he ho.1 ho.2.1 (by grind)
    hk (by unfold middle; grind) (fun i j _ _ _ => hd i j) (fun u h h' => charge_middle hr h h')
  have p3 := lo (z:=false) (c:=fine) hq he (by grind) ho.2.2.1 Rat.le_refl
    hk (by unfold fine; grind) (fun i j _ _ _ => hd i j) (fun u h h' => low1 hr h h')
  exact (p1.join p2 hq ho.1 ho.2.1).join p3 hq (by grind) ho.2.2.1

theorem tail_slope {r i j : Rat} (hi : sw r ≤ i) (hij : i ≤ j) :
    seamY r j - seamY r i = -4*(j-i) := by
  rw [post_sw (Rat.le_trans hi hij),post_sw hi]; unfold down; grind

theorem high_both {q r : Rat} (hq : Active q) (he : r = q-1/2) (z : Bool) :
    Segment q z (seamL r) (endH r) (mh r) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  have hh : endH r ≤ P_star := by unfold endH; grind
  have p1 := hi (z:=z) (k:=-2) hq he Rat.le_refl ho.2.2.2.1 (by grind) (by unfold slopeOK; grind)
    (by intro i j h hij hj; rw [pre_sw hj,pre_sw (Rat.le_trans hij hj)]; unfold up; grind)
    (Or.inl (by grind))
  have p2 := hi (z:=z) (k:=-4) hq he ho.2.2.2.1 ho.2.2.2.2.1 (by grind) (by unfold slopeOK; grind)
    (fun _ _ h hij _ => tail_slope h hij) (Or.inl hh)
  exact p1.join p2 hq (by grind) (by grind)

theorem extra {q r : Rat} (hq : Active q) (he : r = q-1/2) :
    Segment q true (endH r) (seamU r) (me r) := by
  have hr : Valid r := he.symm ▸ valid hq
  have ho := cuts hr
  apply hi hq he (by grind) (by grind) Rat.le_refl (by unfold slopeOK; grind)
  · intro i j hi hij _; exact tail_slope (by grind) hij
  · unfold endH; grind

end FoldPieces
#print axioms FoldPieces.low_true
#print axioms FoldPieces.low_false
#print axioms FoldPieces.high_both
#print axioms FoldPieces.extra