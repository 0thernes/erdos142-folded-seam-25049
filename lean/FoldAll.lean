module
public import Transfer

@[expose] public section

/-! Conditional same-interval endpoint; existing same-grid checked modules reused. -/
namespace FoldAll
open IntervalCut
open FiniteTransfer (layer layer_iff labels covered length_labels count_labels)
open C4cHeight (bin largeDefect)

def Pays (N : Nat) (f : Nat → Nat) (H : Nat → Int) (w : Int) : Prop :=
  ∀ a b c : Nat, a<c → a+c=2*b → c<N →
    f a=1 → f b=1 → f c=1 → largeDefect w (H a) (H b) (H c)

theorem finiteSelection {N : Nat} (f : Nat → Nat)
    (hf : IsIndicator f) (hs : Supported N f) (H : Nat → Int)
    (w : Int) (hw : 0<w) (pay : Pays N f H w)
    (bs : List Int) (hbs : bs ≠ []) (cov : ∀ i<N, f i=1 → bin w (H i) ∈ bs) :
    ∃ g, IsIndicator g ∧ Supported N g ∧ APFree g ∧
      total f N ≤ bs.length * total g N := by
  obtain ⟨l,_,hl⟩ := C4cHeight.finite_bin_average bs (labels f H w N) hbs
    (covered f H w bs N cov)
  rw [length_labels f H w hf, count_labels] at hl
  have hli : IsIndicator (layer f H w l) := by
    intro i
    unfold layer
    split <;> omega
  have hls : Supported N (layer f H w l) := by
    intro i hi
    simp [layer,hs i hi]
  have ha : APFree (layer f H w l) := by
    intro a b c hac hap aa bb cc
    obtain ⟨fa,ea⟩ := layer_iff.mp aa
    obtain ⟨fb,eb⟩ := layer_iff.mp bb
    obtain ⟨fc,ec⟩ := layer_iff.mp cc
    have hc : c<N := by
      apply Classical.byContradiction
      intro h
      have := hs c (by omega)
      omega
    exact C4cHeight.same_bin_excludes_large_defect w (H a) (H b) (H c) hw
      (ea.trans eb.symm) (ec.trans eb.symm) (pay a b c hac hap hc fa fb fc)
  exact ⟨_,hli,hls,ha,hl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rate51 : 100000^51 < (2:Nat)^40*58063^51 := by decide +kernel

theorem rateAmplify (k t : Nat) :
    (100000:Nat)^(k*(51*t)) ≤ 58063^(k*(51*t))*2^(40*k*t) := by
  have h : (100000:Nat)^51 ≤ 58063^51*2^40 := by
    rw [Nat.mul_comm]; exact Nat.le_of_lt rate51
  have hp := Nat.pow_le_pow_left h (k*t)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hp
  rw [show 51*(k*t)=k*(51*t) by ac_rfl, ← Nat.mul_assoc 40 k t] at hp
  exact hp

theorem coefficient (B k t : Nat) :
    B*(51*t)*(2^(20*k*t))^2 * 2^(40*k*t) =
      (51*B)*t*2^(80*k*t) := by
  rw [← Nat.pow_mul]
  rw [show 20*k*t*2=40*k*t by calc
      _ = (20*2)*k*t := by ac_rfl
      _ = _ := rfl]
  rw [Nat.mul_assoc (B*(51*t)), ← Nat.pow_add]
  rw [show 40*k*t+40*k*t=80*k*t by rw [← Nat.add_mul, ← Nat.add_mul]]
  ac_rfl

/-- At every allowed scale, the finite parent count and payment hypothesis
imply the stated AP-free count on the same requested interval [0,N).
The capacity condition identifies the scale; it is not needed for the
algebraic inference once the finite parent is provided. -/
theorem allNEndpoint {N k t B : Nat}
    (_hN : 0<N) (_ht : 1≤t) (_hk : 0<k)
    (_hcap : N≤2^(1020*k^2*t^2))
    (f : Nat → Nat) (hf : IsIndicator f) (hs : Supported N f)
    (H : Nat → Int) (w : Int) (hw : 0<w) (pay : Pays N f H w)
    (bs : List Int) (hbs : bs ≠ []) (cov : ∀ i<N, f i=1 → bin w (H i) ∈ bs)
    (hkeys : bs.length ≤ B*(51*t)*(2^(20*k*t))^2)
    (hcount : N*58063^(k*(51*t)) ≤ total f N*100000^(k*(51*t))) :
    ∃ g, IsIndicator g ∧ Supported N g ∧ APFree g ∧
      N ≤ (51*B)*t*2^(80*k*t)*total g N := by
  obtain ⟨g,hgi,hgs,hga,hsel⟩ := finiteSelection f hf hs H w hw pay bs hbs cov
  refine ⟨g,hgi,hgs,hga,?_⟩
  apply Nat.le_of_mul_le_mul_right (c:=58063^(k*(51*t))) _ (Nat.pow_pos (by decide))
  calc
    _ ≤ total f N*100000^(k*(51*t)) := hcount
    _ ≤ (bs.length*total g N)*100000^(k*(51*t)) :=
      Nat.mul_le_mul_right _ hsel
    _ ≤ (B*(51*t)*(2^(20*k*t))^2*total g N)*(58063^(k*(51*t))*2^(40*k*t)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hkeys) (rateAmplify k t)
    _ = ((B*(51*t)*(2^(20*k*t))^2)*2^(40*k*t))*total g N*58063^(k*(51*t)) := by ac_rfl
    _ = _ := by rw [coefficient]

#print axioms finiteSelection
#print axioms rate51
#print axioms rateAmplify
#print axioms coefficient
#print axioms allNEndpoint
end FoldAll
