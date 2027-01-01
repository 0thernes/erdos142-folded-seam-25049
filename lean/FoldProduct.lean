module
public import FoldChart

@[expose] public section

/-! Finite product count in the actual low-to-high base-B shift encoding.
The high digits are fixed arbitrarily throughout each prefixHit count. -/
namespace FoldProduct
open FoldChart FoldRat IntervalCut FoldScale

def hit {α : Type} (v : Option α) : Nat := if v.isSome then 1 else 0

def input (a : Rat) (x : Nat → Rat) (j r : Nat) : Rat :=
  a * ((shiftDigit j r : Rat) / (B : Rat)) + x r

def successes (n : Nat) (p a : Rat) (x : Nat → Rat) (k : Nat) : Nat :=
  total (fun j => hit (runBlock n p (input a x (B^n*k+j)))) (B^n)

def Single : Prop := ∀ (x : Nat → Rat) (k : Nat),
  B^s * 3629^s ≤ successes s 1 1 x k * (5000 * 6250^s)

def prefixHit (D : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, j => f m (j / D^m) * prefixHit D f m j

theorem product_count {D L U : Nat} (hD : 0 < D)
    (f : Nat → Nat → Nat)
    (h : ∀ m k, L ≤ total (fun j => f m (D*k+j)) D * U)
    (m k : Nat) :
    L^m ≤ total (fun j => prefixHit D f m (D^m*k+j)) (D^m) * U^m := by
  induction m generalizing k with
  | zero => simp [prefixHit, total]
  | succ m ih =>
    let T := fun j => total (fun r => prefixHit D f m (D^m*(D*k+j)+r)) (D^m)
    have decomp : total (fun z => prefixHit D f (m+1) (D^(m+1)*k+z)) (D^(m+1)) =
        total (fun j => f m (D*k+j) * T j) D := by
      conv => lhs; arg 2; rw [Nat.pow_succ']
      rw [total_blocks]
      apply total_congr
      intro j _
      dsimp only [T]
      rw [← FoldAverage.total_mul_left]
      apply total_congr
      intro r hr
      have eq : D^(m+1)*k+(j*D^m+r) = D^m*(D*k+j)+r := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm j, Nat.mul_assoc, Nat.add_assoc]
      rw [eq, prefixHit, Nat.mul_add_div (Nat.pow_pos hD), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [decomp, Nat.pow_succ L, Nat.pow_succ U, Nat.mul_comm (L^m) L]
    calc
      _ ≤ (total (fun j => f m (D*k+j)) D * U) * L^m :=
        Nat.mul_le_mul_right _ (h m k)
      _ = total (fun j => f m (D*k+j) * L^m) D * U := by
        rw [total_congr (fun j => f m (D*k+j) * L^m) (fun j => L^m * f m (D*k+j)) D (fun j _ => Nat.mul_comm _ _),
          FoldAverage.total_mul_left]
        ac_rfl
      _ ≤ total (fun j => f m (D*k+j) * (T j * U^m)) D * U := by
        apply Nat.mul_le_mul_right
        exact total_pointwise _ _ D (fun j _ => Nat.mul_le_mul_left _ (ih (D*k+j)))
      _ = _ := by
        rw [total_congr (fun j => f m (D*k+j) * (T j * U^m))
          (fun j => U^m * (f m (D*k+j) * T j)) D (fun j _ => by ac_rfl),
          FoldAverage.total_mul_left]
        ac_rfl
where
  total_pointwise (g h : Nat → Nat) (n : Nat) (hle : ∀ j < n, g j ≤ h j) :
      total g n ≤ total h n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.add_le_add (ih (fun j hj => hle j (by omega))) (hle n (by omega))

def offset (t b i r : Nat) : Rat := (i : Rat) / ((Q t ^ (b*s+r+1) : Nat) : Rat)

def localHit (t i b j : Nat) := hit (runBlock s 1 (input 1 (offset t b i) j))

theorem digit_split (j b r : Nat) :
    shiftDigit (j / (B^s)^b) r = shiftDigit j (b*s+r) := by
  unfold shiftDigit
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_mul, Nat.mul_comm s b, ← Nat.pow_add]

theorem block_eq (t i b j : Nat) :
    localHit t i b (j / (B^s)^b) = hit (blockRes t j b i) := by
  unfold localHit blockRes
  have eq : input 1 (offset t b i) (j / (B^s)^b) = blockInput t j b i := by
    funext r
    unfold input offset blockInput
    rw [digit_split, Rat.one_mul]
  rw [eq]

theorem prefix_eq_aux {D j : Nat} (f : Nat → Nat → Nat) (g : Nat → Option (List Rat))
    (h : ∀ b, f b (j / D^b) = hit (g b)) (m : Nat) :
    prefixHit D f m j = if allSome g m then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixHit, ih, h]
    cases he : g m <;> simp [hit, allSome, he]

theorem prefix_eq (t i j m : Nat) :
    prefixHit (B^s) (localHit t i) m j =
      if allSome (fun b => blockRes t j b i) m then 1 else 0 :=
  prefix_eq_aux _ _ (fun b => block_eq t i b j) m

theorem family_hits (hs : Single) (t N i : Nat) (hi : i < N) :
    B^(s*(51*t)) * (3629^s)^(51*t) ≤
      total (fun j => familyF t N j i) (B^(s*(51*t))) * (5000*6250^s)^(51*t) := by
  have h := product_count (D := B^s) (L := B^s * 3629^s) (U := 5000 * 6250^s)
    (Nat.pow_pos B_pos) (localHit t i) (fun m k => hs (offset t m i) k) (51*t) 0
  rw [Nat.mul_pow] at h
  rw [Nat.pow_mul B s (51*t)]
  have eq : (fun j => prefixHit (B^s) (localHit t i) (51*t) ((B^s)^(51*t)*0+j)) =
      fun j => familyF t N j i := by
    funext j
    rw [Nat.mul_zero, Nat.zero_add, prefix_eq]
    simp only [familyF, hi, true_and]
  rw [eq] at h
  exact h

end FoldProduct
#print axioms FoldProduct.product_count
#print axioms FoldProduct.family_hits
