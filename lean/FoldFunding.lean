module
public import FoldCharges

@[expose] public section
namespace FoldFunding
open FoldChart FoldTableBridge FoldMassFormula FoldSpline FoldBranch FoldAngle FoldTile FoldRect FoldCharges
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def slopeOK (k : Rat) := k = 1 ∨ k = 2 ∨ k = -2 ∨ k = -4

theorem cost_inc {x y a b p k c : Rat}
    (hk : slopeOK k) (hab : a ≤ b) (hx : -11/20 ≤ x) (hy : -11/20 ≤ y)
    (hd : y-x = 2*k*(b-a)) (hp : P_rat (max x y) ≤ p) :
    (raw y/(2*k)-c*b) - (raw x/(2*k)-c*a) ≤ (p-c)*(b-a) := by
  by_cases h : x ≤ y
  · rw [show max x y = y by grind] at hp
    have ht := FoldConcave.support hy hx
    have hm := Rat.mul_le_mul_of_nonneg_right hp (show 0 ≤ y-x by grind)
    have hh : raw y-raw x ≤ p*(y-x) := by grind
    rw [hd] at hh
    rcases hk with rfl|rfl|rfl|rfl <;> first | grind | rw [show a = b by grind,show x = y by grind]; grind
  · rw [show max x y = x by grind] at hp
    have ht := FoldConcave.support hx hy
    have hm := Rat.mul_le_mul_of_nonneg_right hp (show 0 ≤ x-y by grind)
    have hh : raw x-raw y ≤ p*(x-y) := by grind
    rw [show x-y = -(2*k*(b-a)) by grind] at hh
    rcases hk with rfl|rfl|rfl|rfl <;> grind

theorem primitive {x : Rat → Rat} {k c l h : Rat} (hk : slopeOK k) (hc : 0 ≤ c ∧ c ≤ 1/10)
    (range : ∀ v, l ≤ v → v ≤ h → -11/20 ≤ x v)
    (hd : ∀ a b, l ≤ a → a ≤ b → b ≤ h → x b-x a = 2*k*(b-a)) :
    Primitive (fun v => P_rat (x v) - c) (fun v => raw (x v)/(2*k)-c*v) l h (decide (0 < k)) := by
  constructor
  · intro v hv hv'
    have hh : 1/10 ≤ P_rat (x v) := Rat.le_trans (by decide +kernel : 1/10 ≤ Z 11958508214)
      (spline.bounds _ (by rw [Xmin]; exact range _ hv hv')).1
    grind
  · intro a b ha hab hb
    have hx := range a ha (by grind)
    have hy := range b (by grind) hb
    have hh := cost_inc (c:=c) hk hab hx hy (hd a b ha hab hb)
      (P_rat_bounds (show -11/20 ≤ max (x a) (x b) by grind)).2
    have hn := Rat.mul_nonneg hc.1 (show 0 ≤ b-a by grind)
    grind
  · intro q a b hq hq' ha hab hb hor
    have hx := range a ha (by grind)
    have hy := range b (by grind) hb
    apply cost_inc hk hab hx hy (hd a b ha hab hb)
    apply P_rat_mono (by grind)
    have hh := hd a b ha hab hb
    simp only [decide_eq_true_eq] at hor
    split at hor
    · have ht := hd b q (by grind) hor hq'
      rcases hk with rfl|rfl|rfl|rfl <;> grind
    · have ht := hd q a hq hor (by grind)
      rcases hk with rfl|rfl|rfl|rfl <;> grind

def mask (f : Rat → Rat) (a b v : Rat) := if a < v ∧ v < b then f v else 0
def Funds (f : Rat → Rat) (a b m : Rat) :=
  Lower (fun y => mask f a b (liftFrom 0 y)) m

theorem Funds.add {f : Rat → Rat} {a b c m n : Rat} (h : Funds f a b m) (g : Funds f b c n)
    (nn : ∀ v, 0 ≤ f v) (ha : a ≤ b) (hb : b ≤ c) : Funds f a c (m+n) := by
  apply Lower.weaken (Lower.add h g) Rat.le_refl
  intro y; have h0 := nn (liftFrom 0 y)
  unfold mask; grind

def pos (z : Bool) (u : Rat) := (u+offset z)/2
def sheet (q : Rat) (z : Bool) (v : Rat) :=
  singleSheet D (q-1/2) (2*v-offset z) z
def Segment (q : Rat) (z : Bool) (a b m : Rat) := Funds (sheet q z) (pos z a) (pos z b) m
def Active (q : Rat) := 486/1000+eta < q ∧ q < 522/1000-eta

theorem Segment.join {q a b c m n : Rat} {z : Bool} (h : Segment q z a b m)
    (g : Segment q z b c n) (hq : Active q) (ha : a ≤ b) (hb : b ≤ c) :
    Segment q z a c (m+n) :=
  Funds.add h g (fun _ => sheet_nn hq _ _) (by unfold pos; grind) (by unfold pos; grind)

def fee (x : Rat → Rat) (a b k c : Rat) := (raw (x b)-raw (x a))/(2*k)-c*(b-a)/2-3*eta

theorem fund {x : Rat → Rat} {q a b k c : Rat} {z : Bool} (hq : Active q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hk : slopeOK k) (hc : 0 ≤ c ∧ c ≤ 1/10)
    (hl : ∀ u, a ≤ u → u ≤ b → -11/20 ≤ x u)
    (hd : ∀ i j, a ≤ i → i ≤ j → j ≤ b → x j-x i = k*(j-i))
    (pay : ∀ u, a+eta < u → u < b-eta → P_rat (x u) - c ≤ singleSheet D (q-1/2) u z) :
    Segment q z a b (fee x a b k c) := by
  have hp : 0 ≤ pos z a ∧ pos z a ≤ pos z b ∧ pos z b ≤ 0+1 := by
    unfold pos offset; split <;> grind
  have pr := primitive (x:=fun v => x (2*v-offset z)) (l:=pos z a) (h:=pos z b) hk hc
    (by intro v hv hv'; apply hl <;> unfold pos at * <;> grind)
    (by
      intro i j hi hij hj
      have h := hd (2*i-offset z) (2*j-offset z) (by unfold pos at *; grind)
        (by grind) (by unfold pos at *; grind)
      grind)
  have h := piece_lower pr hp.1 hp.2.2 hp.2.1
  unfold Segment Funds
  refine Lower.weaken h ?_ ?_
  · rw [show 2 * pos z b - offset z = b by unfold pos; grind,
        show 2 * pos z a - offset z = a by unfold pos; grind]
    unfold fee pos; rcases hk with rfl|rfl|rfl|rfl <;> grind
  · intro y
    have hh := sheet_nn hq (2*liftFrom 0 y-offset z) z
    have he : 0 < eta := by unfold eta; grind
    unfold piece mask sheet; dsimp only
    split
    · rename_i hm
      rw [ite_eq_left (by grind : pos z a < liftFrom 0 y ∧ liftFrom 0 y < pos z b)]
      apply pay <;> unfold pos at hm <;> grind
    · split <;> grind

end FoldFunding
#print axioms FoldFunding.primitive
#print axioms FoldFunding.fund