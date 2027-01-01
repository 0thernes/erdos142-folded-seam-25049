module
public import FoldGridSum

@[expose] public section
namespace FoldDiscrepancy
open FoldChart FoldMass FoldRat FoldScale FoldGridSum

def mesh : Rat := 1/100000000000001

theorem telescope (A f : Nat → Rat) (n : Nat)
    (h : ∀ j < n, A (j+1) - A j ≤ f j) :
    A n - A 0 ≤ rtotal f n := by
  induction n with
  | zero => rw [rtotal]; grind
  | succ n ih =>
    rw [rtotal]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    grind

def clip (a b x : Rat) : Rat := min b (max a x)

theorem clip_facts {a b x y : Rat} (hab : a ≤ b) (hxy : x ≤ y) :
    a ≤ clip a b x ∧ clip a b x ≤ clip a b y ∧ clip a b y ≤ b ∧
    clip a b y - clip a b x ≤ y-x ∧
    (clip a b x < clip a b y → x ≤ clip a b x ∧ clip a b y ≤ y) := by
  unfold clip
  grind

private theorem end_loss {T a l r b u v w z : Rat}
    (h1 : (100000000000001:Rat)*w - 100000000000001*v ≤ T)
    (h2 : v-u ≤ l-a) (h3 : z-w ≤ b-r) (hl : l=a+mesh) (hr : r=b-mesh) :
    (100000000000001:Rat)*(z-u)-2 ≤ T := by
  unfold mesh at hl hr
  grind

private theorem small {T a b u v : Rat} (h : v-u ≤ b-a)
    (hz : (100000000000001:Rat)*0 ≤ T) (hs : ¬ a+mesh ≤ b-mesh) :
    (100000000000001:Rat)*(v-u)-2 ≤ T := by
  unfold mesh at hs
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- One translated mesh, either orientation. The primitive is specified only
by its increment bounds. No real integration or continuity axiom is used. -/
theorem discrepancy (f U : Rat → Rat) (lo a b : Rat) (asc : Bool)
    (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b)
    (nn : ∀ q, 0 ≤ f q)
    (bound : ∀ x y, a ≤ x → x ≤ y → y ≤ b → U y - U x ≤ y-x)
    (slope : ∀ q x y, a < q → q < b → a ≤ x → x ≤ y → y ≤ b →
      (if asc then y ≤ q else q ≤ x) → U y - U x ≤ f q * (y-x))
    (c z : Rat) (hc : Scale c) :
    (B:Rat)*(U b - U a) - 2 ≤ rtotal (fun j => f (liftFrom lo (grid c z j))) B := by
  obtain ⟨u,hu,hu',he⟩ := sorted f lo z c hc
  rw [he]
  by_cases hlen : a + mesh ≤ b - mesh
  · let l := a+mesh
    let r := b-mesh
    let X := fun j => node lo u j - (if asc then mesh else 0)
    let p := fun j => clip l r (X j)
    have pl : p 0 = l := by
      unfold p clip l r X node mesh
      rw [bval]
      unfold mesh at hlen
      split <;> grind
    have pr : p B = r := by
      unfold p clip l r X node mesh
      rw [bval]
      unfold mesh at hlen
      split <;> grind
    have hs : (B:Rat)*U (p B) - (B:Rat)*U (p 0) ≤ rtotal (fun j => f (node lo u j)) B := by
      apply telescope (fun j => (B:Rat)*U (p j))
      intro j _
      have dx : X (j+1) = X j + mesh := by
        unfold X node mesh
        rw [bval, Rat.natCast_add]
        grind
      have hm : 0 < mesh := by unfold mesh; grind
      have cf := clip_facts hlen (show X j ≤ X (j+1) by grind)
      change l ≤ p j ∧ p j ≤ p (j+1) ∧ p (j+1) ≤ r ∧
        p (j+1)-p j ≤ X (j+1)-X j ∧
        (p j < p (j+1) → X j ≤ p j ∧ p (j+1) ≤ X (j+1)) at cf
      have h0 := nn (node lo u j)
      by_cases eq : p j = p (j+1)
      · rw [eq]; grind
      have lt : p j < p (j+1) := by grind
      have e := cf.2.2.2.2 lt
      have qx : X j = node lo u j - (if asc then mesh else 0) := rfl
      have hq : a < node lo u j ∧ node lo u j < b ∧
          (if asc then p (j+1) ≤ node lo u j else node lo u j ≤ p j) := by
        change a+mesh ≤ p j ∧ _ at cf
        have hr : p (j+1) ≤ b-mesh := cf.2.2.1
        split <;> grind
      have h1 := slope _ _ _ hq.1 hq.2.1 (show a ≤ p j by have : a+mesh ≤ p j := cf.1; grind)
        cf.2.1 (by have : p (j+1) ≤ b-mesh := cf.2.2.1; grind) hq.2.2
      have h2 := Rat.mul_le_mul_of_nonneg_left (show p (j+1) - p j ≤ mesh by grind) h0
      rw [bval]
      unfold mesh at h2
      grind
    rw [pr, pl] at hs
    have hm : 0 < mesh := by unfold mesh; grind
    have hl := bound a l Rat.le_refl (by unfold l; grind) (by unfold l; grind)
    have hr := bound r b (by unfold r; grind) (by unfold r; grind) Rat.le_refl
    have el : l = a+mesh := rfl
    have er : r = b-mesh := rfl
    rw [bval] at hs ⊢
    exact end_loss hs hl hr el er
  · have h := bound a b Rat.le_refl hab Rat.le_refl
    have hz := rtotal_mono (fun _ => 0) (fun j => f (node lo u j)) B (fun j _ => nn _)
    rw [rtotal_const,bval] at hz
    rw [bval]
    exact small h hz hlen

def window (a b q : Rat) : Rat := if a < q ∧ q < b then 1 else 0

theorem interval (lo a b : Rat) (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b)
    (c z : Rat) (hc : Scale c) :
    (B:Rat)*(b-a) - 2 ≤ rtotal (fun j => window a b (liftFrom lo (grid c z j))) B := by
  apply discrepancy _ (fun t => t) _ _ _ true ha hb hab _ _ _ _ _ hc
  · intro q; unfold window; split <;> grind
  · intros; exact Rat.le_refl
  · intro q x y h1 h2 _ _ _ _
    unfold window
    rw [ite_eq_left (And.intro h1 h2), Rat.one_mul]
    exact Rat.le_refl

end FoldDiscrepancy
#print axioms FoldDiscrepancy.discrepancy
#print axioms FoldDiscrepancy.interval
