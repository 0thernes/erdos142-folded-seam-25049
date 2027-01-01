module
public import FoldCurve

@[expose] public section
namespace FoldSmall
open FoldChart FoldTable FoldTableOrd FoldTableBridge FoldProbe FoldPayCheck FoldMassFormula FoldCurve FoldBand
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def above (n d : Int) (k : Nat) : Bool :=
  (probe tree n d).1 && rLt (probe tree n d).2.2 ((k:Int),10000000000)

def below (n d : Int) (k : Nat) : Bool :=
  (probe tree n d).1 && rLt ((k:Int),10000000000) (probe tree n d).2.2

theorem witness (k : Nat) : Represents ((k:Int),10000000000) (pay k) :=
  ⟨by dsimp only; decide +kernel,by unfold toRat pay; dsimp only; push_cast; grind⟩

theorem upper (n d : Int) {x : Rat} {k : Nat} (hx : point n d = x) (h : above n d k = true) :
    raw x ≤ pay k := by
  have hh := Bool.and_eq_true_iff.mp h
  rw [← hx]; exact Rat.le_of_lt ((tree_ok n d hh.1).2.lt (witness k) hh.2)

theorem lower (n d : Int) {x : Rat} {k : Nat} (hx : point n d = x) (h : below n d k = true) :
    pay k ≤ raw x := by
  have hh := Bool.and_eq_true_iff.mp h
  rw [← hx]; exact Rat.le_of_lt ((witness k).lt (tree_ok n d hh.1).2 hh.2)

theorem flat : pay 5826395898 ≤ raw (43/100) := lower 43 100 (by decide +kernel) (by decide +kernel)
theorem a0 : raw a_c ≤ pay 591557655 := upper (-293) 1000 (by decide +kernel) (by decide +kernel)
theorem a1 : raw ap_c ≤ pay 725537055 := upper (-257) 1000 (by decide +kernel) (by decide +kernel)

def width : Rat := (36/1000)/16
def rj (j : Nat) : Rat := -14/1000+(j:Rat)*width
def check (r : Rat) (k a b c d : Nat) := 8*lam*pay k ≤
    4*linear r + 10*(pay 5826395898-43/100) - 2*pay 591557655 - 2*pay 725537055 -
    2*pay a - 2*pay b - pay c - pay d - 264*eta

instance (r : Rat) (k a b c d : Nat) : Decidable (check r k a b c d) := by unfold check; infer_instance

private theorem arithmetic {z t u v a b c d t' u' v' a' b' c' d' e w : Rat}
    (ht : t' ≤ t) (hu : u ≤ u') (hv : v ≤ v') (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') (hd : d ≤ d')
    (h : 8*w ≤ 4*z+10*(t'-43/100)-2*u'-2*v'-2*a'-2*b'-c'-d'-264*e) :
    w ≤ (4*z+10*(t-43/100)-2*u-2*v-2*a-2*b-c-d-264*e)/8 := by grind

theorem receipt (r : Rat) (k a b c d : Nat) (ha : raw (xa r) ≤ pay a) (hb : raw (xb r) ≤ pay b)
    (hc : raw (xc r) ≤ pay c) (hd : raw (xd r) ≤ pay d) (h : check r k a b c d) :
    lam*pay k ≤ score r := by
  have h0 := flat
  have h1 := a0
  have h2 := a1
  unfold check at h
  rw [Rat.mul_assoc] at h
  exact arithmetic h0 h1 h2 ha hb hc hd h

end FoldSmall
#print axioms FoldSmall.receipt