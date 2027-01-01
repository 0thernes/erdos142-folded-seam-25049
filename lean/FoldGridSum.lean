module
public import FoldMass

@[expose] public section
namespace FoldGridSum
open FoldChart FoldMass FoldRat FoldScale

theorem bval : (B : Rat) = 100000000000001 := by decide +kernel
theorem bpos : (0 : Rat) < (B : Rat) := by exact_mod_cast B_pos

theorem lift_add (lo x : Rat) (m : Int) : liftFrom lo (x + (m : Rat)) = liftFrom lo x := by
  unfold liftFrom
  rw [show x + (m : Rat) - lo = (x-lo) + (m : Rat) by grind, frac_add_int]

theorem integral_scale {a : Rat} (h : Scale a) : ∃ m : Int, a = (m : Rat) := by
  induction h with
  | one => exact ⟨1, by grind⟩
  | next _ ih =>
    obtain ⟨m, rfl⟩ := ih
    exact ⟨-2*m, by push_cast; grind⟩

theorem natModCast (j : Nat) :
    ((j%B : Nat) : Rat) + (B : Rat) * ((j/B : Nat) : Rat) = (j : Rat) := by
  exact_mod_cast Nat.mod_add_div j B

theorem reduce_scale (f : Rat → Rat) (lo x a : Rat) (ha : Scale a) :
    rtotal (fun j => f (liftFrom lo (grid a x j))) B =
      rtotal (fun j => f (liftFrom lo (grid 1 x j))) B := by
  induction ha with
  | one => rfl
  | @next a ha ih =>
    rw [← ih, ← rtotal_neg_mod (fun j => f (liftFrom lo (grid a x j))) B_pos]
    rw [← rtotal_mul_two (fun j => f (liftFrom lo (grid a x ((B-j)%B)))) B_pos B_odd]
    apply rtotal_congr
    intro j hj
    obtain ⟨m, hm⟩ := integral_scale ha
    have hn : grid (-2*a) x j =
        grid a x ((B - (2*j)%B)%B) + ((m * ((((B-(2*j)%B)/B : Nat) : Int) - (((2*j)/B : Nat) : Int) - 1) : Int) : Rat) := by
      let t := (2*j)%B
      have ht : t ≤ B := Nat.le_of_lt (Nat.mod_lt _ B_pos)
      have hsub : ((B-t : Nat) : Rat) = (B : Rat) - (t : Rat) := by
        have h : ((B-t : Nat) : Rat) + (t : Rat) = (B : Rat) := by exact_mod_cast Nat.sub_add_cancel ht
        grind
      have hh := natModCast (B-t)
      rw [hsub] at hh
      have hh' := natModCast (2*j)
      rw [Rat.natCast_mul] at hh'
      have hs : (((B-t)%B : Nat) : Rat) =
          (B:Rat) - 2*(j:Rat) + (B:Rat)*(((2*j)/B : Nat) : Rat) - (B:Rat)*(((B-t)/B : Nat) : Rat) := by
        dsimp only [t] at *; grind
      unfold grid
      rw [hs,hm]
      simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_one]
      have := bpos
      grind
    rw [hn,lift_add]

def node (lo u : Rat) (j : Nat) := lo + ((j : Rat) + u) / (B : Rat)

theorem node_bounds {u : Rat} (hu : 0 ≤ u) (hu' : u < 1) {j : Nat} (hj : j < B) :
    (0 : Rat) ≤ ((j : Rat)+u)/(B:Rat) ∧ ((j : Rat)+u)/(B:Rat) < 1 := by
  have hj' : (j : Rat)+1 ≤ (B : Rat) := by exact_mod_cast hj
  have h0 : (0 : Rat) ≤ (j : Rat) := Rat.natCast_nonneg
  exact ⟨Rat.not_lt.mp (by rw [Rat.div_lt_iff bpos]; grind), (Rat.div_lt_iff bpos).mpr (by grind)⟩

theorem sorted (f : Rat → Rat) (lo x a : Rat) (ha : Scale a) :
    ∃ u : Rat, 0 ≤ u ∧ u < 1 ∧
      rtotal (fun j => f (liftFrom lo (grid a x j))) B =
      rtotal (fun j => f (node lo u j)) B := by
  rw [reduce_scale f lo x a ha]
  let t := (B : Rat)*(x-lo)
  let u := frac t
  let c := (t.floor % (B : Int)).toNat
  have hu : 0 ≤ u := frac_nonneg _
  have h1 : u < 1 := frac_lt_one _
  refine ⟨u,hu,h1,?_⟩
  have hc : (c : Int) + (B : Int)*(t.floor / (B : Int)) = t.floor := by
    dsimp only [c]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt B_pos))]
    exact Int.emod_add_mul_ediv _ _
  have hr : (c : Rat) + (B : Rat)*((t.floor / (B : Int) : Int) : Rat) = (t.floor : Rat) := by
    have h : (((c : Int) + (B : Int)*(t.floor / (B : Int)) : Int) : Rat) = (t.floor : Rat) :=
      congrArg (fun z : Int => (z : Rat)) hc
    push_cast at h
    exact h
  rw [← rtotal_add_mod (fun j => f (node lo u j)) B_pos c]
  apply rtotal_congr
  intro j _
  have hh := natModCast (j+c)
  rw [Rat.natCast_add] at hh
  have hfm := frac_sub_eq_int t
  have he : grid 1 x j - lo = ((((j+c)%B : Nat):Rat)+u)/(B:Rat) +
      (((t.floor / (B : Int)) + (((j+c)/B : Nat) : Int) : Int) : Rat) := by
    unfold grid
    simp only [Rat.intCast_add, Rat.intCast_natCast]
    have hp := bpos
    have hx : (B:Rat)*(x-lo) = u + (c:Rat) + (B:Rat)*((t.floor / (B : Int) : Int) : Rat) := by
      change t = frac t + (c : Rat) + _
      grind
    grind
  unfold liftFrom node
  obtain ⟨h0,hlt⟩ := node_bounds hu h1 (Nat.mod_lt (j+c) B_pos)
  rw [he,frac_add_int,frac_eq_self h0 hlt]

end FoldGridSum
#print axioms FoldGridSum.sorted
