module
public import FoldBranch
public import FoldWitness

@[expose] public section
namespace FoldBand
open FoldChart FoldMass FoldRat FoldScale FoldGridSum FoldDiscrepancy FoldRows FoldBranch

def pay (k : Nat) : Rat := (k:Rat)/10000000000
theorem pay_nn (k : Nat) : 0 ≤ pay k := by
  have h : (0:Rat) ≤ (k:Rat) := Rat.natCast_nonneg
  unfold pay; grind

def bands (d : Rat) : List Nat → Rat → Rat → Rat
  | [], _, _ => 0
  | k::ks, l, q => pay k * window (l+eta) (l+d-eta) q + bands d ks (l+d) q

theorem endpt (l d : Rat) (ks : List Nat) :
    l + ((ks.length+1:Nat):Rat)*d = l+d + (ks.length:Rat)*d := by push_cast; grind

theorem outside (d : Rat) (ks : List Nat) (l q : Rat) (hd : 0 ≤ d)
    (h : ¬(l+eta < q ∧ q < l + (ks.length:Rat)*d-eta)) : bands d ks l q = 0 := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    rw [List.length_cons,endpt] at h
    have h0 : 0 ≤ (ks.length:Rat)*d := Rat.mul_nonneg Rat.natCast_nonneg hd
    rw [bands,ih (l+d) (by grind)]
    unfold window; split <;> grind

theorem band_lower {d : Rat} (hd : 2*eta ≤ d) (ks : List Nat) (lo l : Rat)
    (hl : lo ≤ l) (hu : l+(ks.length:Rat)*d ≤ lo+1) :
    Lower (fun y => bands d ks l (liftFrom lo y)) (pay ks.sum * (d-3*eta)) := by
  induction ks generalizing l with
  | nil =>
    intro c hc z
    simp only [bands,rtotal_const,List.sum_nil,pay]
    grind
  | cons k ks ih =>
    rw [List.length_cons,endpt] at hu
    have he : 0 < eta := by unfold eta; grind
    have h0 : 0 ≤ (ks.length:Rat)*d := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    have hh := ih (l+d) (by grind) hu
    have hh0 : Lower (fun y => pay k * window (l+eta) (l+d-eta) (liftFrom lo y))
        (pay k*(d-3*eta)) := by
      intro c hc z
      have h1 := interval lo (l+eta) (l+d-eta) (by grind) (by grind) (by grind) c z hc
      have h2 : (B:Rat)*(d-3*eta) ≤ (B:Rat)*((l+d-eta)-(l+eta))-2 := by
        rw [bval]; unfold eta; grind
      rw [rtotal_mul_left, Rat.mul_comm (pay k), ← Rat.mul_assoc, Rat.mul_comm _ (pay k)]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h2 h1) (pay_nn _)
    have add : pay (k::ks).sum * (d-3*eta) = pay k*(d-3*eta)+pay ks.sum*(d-3*eta) := by
      rw [List.sum_cons]; unfold pay; push_cast; grind
    rw [add]
    exact hh0.add hh

def Paid (d : Rat) (ks : List Nat) (l : Rat) (f : Rat → Rat) : Prop :=
  ∀ q, l+eta < q ∧ q < l+(ks.length:Rat)*d-eta → bands d ks l q ≤ f q

theorem bands_le {d : Rat} (ks : List Nat) (l : Rat) (f : Rat → Rat)
    (hd : 0 ≤ d) (hn : ∀ q, l+eta < q ∧ q < l+(ks.length:Rat)*d-eta → 0 ≤ f q)
    (each : ∀ (j k : Nat), ks[j]? = some k → ∀ q, l+(j:Rat)*d+eta < q ∧
      q < l+(j:Rat)*d+d-eta → pay k ≤ f q) :
    Paid d ks l f := by
  induction ks generalizing l with
  | nil => exact hn
  | cons k ks ih =>
    intro q hq
    rw [List.length_cons,endpt] at hq
    have hnn := hn q (by rw [List.length_cons,endpt]; exact hq)
    have he : 0 < eta := by unfold eta; grind
    have htail : Paid d ks (l+d) f := by
      refine ih (l+d) ?_ ?_
      · intro v hv; apply hn; rw [List.length_cons,endpt]; grind
      · intro i a ha v hv
        apply each (i+1) a (by simpa using ha)
        push_cast; grind
    rw [bands]
    unfold window
    split
    · rename_i h
      rw [Rat.mul_one,outside _ _ _ _ hd (by grind),Rat.add_zero]
      apply each 0 k (by simp)
      push_cast; grind
    · rw [Rat.mul_zero,Rat.zero_add]
      by_cases ht : l+d+eta < q
      · exact htail q ⟨ht,hq.2⟩
      · rw [outside _ _ _ _ hd (by grind)]
        exact hnn

def dr : Rat := (36/1000)/2048
def dh : Rat := (18/1000)/32
def S (q : Rat) := bands dr FoldWitness.angular (486/1000) q
def T (q : Rat) := bands dh FoldWitness.restricted (736/1000) q

theorem endA : 486/1000 + (FoldWitness.angular.length:Rat)*dr = 522/1000 := by
  rw [FoldWitness.lenA]; decide +kernel
theorem endT : 736/1000 + (FoldWitness.restricted.length:Rat)*dh = 754/1000 := by
  rw [FoldWitness.lenR]; decide +kernel

theorem S_zero {q : Rat} (h : ¬ (486/1000+eta < q ∧ q < 522/1000-eta)) : S q = 0 :=
  outside _ _ _ _ (by unfold dr; grind) (by rw [endA]; exact h)
theorem T_zero {q : Rat} (h : ¬ (736/1000+eta < q ∧ q < 754/1000-eta)) : T q = 0 :=
  outside _ _ _ _ (by unfold dh; grind) (by rw [endT]; exact h)

end FoldBand
#print axioms FoldBand.band_lower
#print axioms FoldBand.bands_le
