module
public import FoldProduct

@[expose] public section
namespace FoldMass
open FoldChart FoldRat FoldProduct FoldScale IntervalCut

abbrev StreamR := Nat → Rat
abbrev Test := StreamR → Option (List Rat)

inductive Scale : Rat → Prop
  | one : Scale 1
  | next {a} : Scale a → Scale (-2*a)

def unit : Nat → Rat
  | 0 => 1 / 5000
  | n+1 => unit n * ((B : Rat) * lam)

theorem unit_pos (n : Nat) : 0 < unit n := by
  induction n with
  | zero => rw [unit]; grind
  | succ n ih =>
    rw [unit]
    exact Rat.mul_pos ih (Rat.mul_pos (by exact_mod_cast B_pos) (by unfold lam; grind))

theorem unit_eq (n : Nat) :
    unit n * ((5000*6250^n : Nat) : Rat) = ((B^n * 3629^n : Nat) : Rat) := by
  induction n with
  | zero => simp only [unit, Nat.pow_zero, Nat.mul_one]; push_cast; grind
  | succ n ih =>
    rw [unit, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    unfold lam
    push_cast at ih ⊢
    grind

def Good (n : Nat) (f : Test) (w : Rat) : Prop :=
  ∀ a, Scale a → ∀ (x : StreamR) (k : Nat),
  unit n * w ≤ ((total (fun j => hit (f (input a x (B^n*k+j)))) (B^n) : Nat) : Rat)

theorem good_single (g : Good s (runBlock s 1) 1) : Single := by
  intro x k
  have h := g 1 Scale.one x k
  rw [Rat.mul_one] at h
  have hpos : (0 : Rat) < ((5000 * 6250^s : Nat) : Rat) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 5000) (Nat.pow_pos (by decide : 0 < 6250) (n := s))
  have hh := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos)
  rw [unit_eq, ← Rat.natCast_mul] at hh
  exact Rat.natCast_le_natCast.mp hh

theorem zero (n : Nat) (f : Test) : Good n f 0 := by
  intro a ha x k
  rw [Rat.mul_zero]
  exact Rat.natCast_nonneg

theorem done (qs : List Rat) : Good 0 (fun _ => some qs) 5000 := by
  intro a ha x k
  simp only [unit, Nat.pow_zero, total, hit, Option.isSome_some, ↓reduceIte]
  push_cast; grind

theorem Good.mono {n : Nat} {f : Test} {w v : Rat} (h : Good n f w) (hv : v ≤ w) :
    Good n f v := by
  intro a ha x k
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt (unit_pos n))) (h a ha x k)

theorem Good.map {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (g : List Rat → List Rat) :
    Good n (fun W => (f W).map g) w := by
  intro a ha x k
  simpa only [hit,Option.isSome_map] using h a ha x k

theorem Good.translate {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (b : StreamR) :
    Good n (fun W => f (fun i => W i + b i)) w := by
  intro a ha x k
  have eq (j : Nat) : (fun i => input a x j i + b i) = input a (fun i => x i + b i) j := by
    funext i
    unfold input
    rw [Rat.add_assoc]
  simp only [eq]
  exact h a ha _ k

theorem Good.reflect {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (b : StreamR) :
    Good n (fun W => f (fun i => -2 * W i + b i)) w := by
  intro a ha x k
  have eq (j : Nat) : (fun i => -2 * input a x j i + b i) =
      input (-2*a) (fun i => -2*x i + b i) j := by
    funext i
    unfold input
    grind
  simp only [eq]
  exact h _ (.next ha) _ k

theorem Good.left {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (z : Rat) :
    Good n (fun W => f (tailL z W)) w := h.translate (fun i => beta i * z)

theorem Good.right {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (z : Rat) :
    Good n (fun W => f (tailH z W)) w := by
  unfold tailH
  simpa only [Rat.add_assoc] using h.reflect (fun i => 1/2 + beta i * z)

def grid (a x : Rat) (j : Nat) : Rat := a * ((j : Rat) / (B : Rat)) + x

def Row (v : Rat → Rat) (w : Rat) : Prop :=
  ∀ a, Scale a → ∀ x, (B : Rat)*lam*w ≤ rtotal (fun j => v (grid a x j)) B

theorem first_digit (a : Rat) (x : StreamR) (k j : Nat) (hj : j < B) :
    input a x (B*k+j) 0 = grid a (x 0) j := by
  unfold input grid shiftDigit
  rw [Nat.pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem rest_digits (a : Rat) (x : StreamR) (k j : Nat) (hj : j < B) :
    shift1 (input a x (B*k+j)) = input a (shift1 x) k := by
  funext i
  unfold shift1 input shiftDigit
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hj, Nat.add_zero]

theorem step {n : Nat} (f : Rat → Test) (v : Rat → Rat) {w : Rat}
    (h : ∀ y, Good n (f y) (v y)) (r : Row v w) :
    Good (n+1) (fun W => f (W 0) (shift1 W)) w := by
  intro a ha x k
  let A := fun j i => hit (f (grid a (x 0) j) (input a (shift1 x) (B^n*k+i)))
  have hs := Rat.mul_le_mul_of_nonneg_left (r a ha (x 0)) (Rat.le_of_lt (unit_pos n))
  rw [unit, Rat.mul_assoc]
  rw [← rtotal_mul_left] at hs
  refine Rat.le_trans hs (Rat.le_trans (b := rtotal (fun j => (total (A j) (B^n) : Rat)) B) ?_ ?_)
  · apply rtotal_mono
    intro j _
    exact h _ a ha _ k
  · rw [rtotal_of_nat (fun j => total (A j) (B^n)), FoldAverage.swapTotals]
    apply Rat.le_iff_lt_or_eq.mpr
    right
    congr 1
    conv => rhs; arg 2; rw [Nat.pow_succ]
    rw [total_blocks]
    apply total_congr
    intro i _
    apply total_congr
    intro j hj
    have idx : B^(n+1)*k+(i*B+j) = B*(B^n*k+i)+j := by
      rw [Nat.pow_succ', Nat.mul_add, Nat.mul_comm i B, Nat.mul_assoc, Nat.add_assoc]
    dsimp only [A]
    rw [idx, first_digit _ _ _ _ hj, rest_digits _ _ _ _ hj]
end FoldMass
#print axioms FoldMass.step
#print axioms FoldMass.good_single
