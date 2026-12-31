module
public import Init

@[expose] public section

namespace LeastColumn

/-- The column index is e+1. Works with composite bases and signed steps. -/
theorem first_failure (M t : Int) (D : Nat) (h : ¬ M ^ D ∣ t) :
    ∃ e : Nat, e < D ∧ M^e ∣ t ∧ ¬ M^(e+1) ∣ t := by
  induction D with
  | zero => simp at h
  | succ n ih =>
    by_cases h0 : M ^ n ∣ t
    · exact ⟨n, Nat.lt_succ_self _, h0, h⟩
    · obtain ⟨e, he, ht, hn⟩ := ih h0
      exact ⟨e, by omega, ht, hn⟩

theorem divide_two {M v : Int} (odd : M % 2 = 1) (h : M ∣ 2*v) :
    M ∣ v := by
  obtain ⟨k,hk⟩ := h
  have hodd : M = 2*(M/2) + 1 := by omega
  have hm := congrArg (fun a : Int => a*v) hodd
  have hc := congrArg (fun a : Int => (M/2)*a) hk
  refine ⟨v - (M/2)*k, ?_⟩
  grind

theorem cancel_pow_two {M v : Int} (odd : M % 2 = 1) (k : Nat)
    (h : M ∣ 2^k*v) : M ∣ v := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply divide_two odd
    rw [Int.pow_succ, Int.mul_comm (2^k), Int.mul_assoc] at h
    exact h

theorem earlier {M t : Int} {e : Nat} (ht : M^e ∣ t)
    {i : Nat} (hi : i ≤ e) : M^i ∣ t := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hi
  rw [hl, Int.pow_add] at ht
  exact Int.dvd_trans (Int.dvd_mul_right _ _) ht

theorem residue_endpoints {x t m : Int} (h : m ∣ t) (b : Int) :
    (x-t+b)%m = (x+b)%m ∧ (x+t+b)%m = (x+b)%m := by
  constructor
  · apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rw [show (x-t+b)-(x+b) = -t by omega];exact Int.dvd_neg.mpr h
  · apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rwa [show (x+t+b)-(x+b) = t by omega]

theorem divisibility_gap {m v : Int} (h : m ∣ v) (hn : v ≠ 0) :
    m ≤ (v.natAbs : Int) := by
  by_cases hp : 0 < v
  · have := Int.le_of_dvd hp h;omega
  · have := Int.le_of_dvd (by omega : 0 < -v) (Int.dvd_neg.mpr h);omega

/-- Unnormalized gap for every possible wrap q, simultaneously in k. -/
theorem gap {M t : Int} {e : Nat} (hM : 1 < M) (odd : M % 2 = 1)
    (ht : M^e ∣ t) (hn : ¬ M^(e+1) ∣ t) (k : Nat) (q : Int) :
    M^e ≤ ((2^(k+1)*t - q*M^(e+1)).natAbs : Int) := by
  apply divisibility_gap
  · apply Int.dvd_sub (Int.dvd_mul_of_dvd_right ht)
    rw [Int.pow_succ]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_right _ _)
  · obtain ⟨v, hv⟩ := ht
    intro hz
    have hc : M^e * (2^(k+1)*v) = M^e * (M*q) := by
      rw [hv,Int.pow_succ M] at hz
      grind
    have hp : 0 < M^e := Int.pow_pos (by omega)
    have hm := Int.eq_of_mul_eq_mul_left (by omega : M^e ≠ 0) hc
    obtain ⟨s,hs⟩ := cancel_pow_two odd (k+1) (v:=v) ⟨q,hm⟩
    apply hn
    exact ⟨s, by rw [hv,hs,Int.pow_succ,Int.mul_assoc]⟩

/-- The numerator of column j on a common integer grid, with an arbitrary
    common shift b (measured here in units of that column). -/
def num (M : Int) (j : Nat) (x b : Int) := (x+b) % (M^j)

theorem shifted_gap {M t : Int} {e : Nat} (hM : 1 < M) (odd : M % 2 = 1)
    (ht : M^e ∣ t) (hn : ¬ M^(e+1) ∣ t) (x b : Int) (k : Nat) (q : Int) :
    M^e ≤ ((2^k*(num M (e+1) (x+t) b - num M (e+1) (x-t) b) -
      q*M^(e+1)).natAbs : Int) := by
  let P := M^(e+1)
  let s := (x+t+b)/P - (x-t+b)/P
  have he : num M (e+1) (x+t) b - num M (e+1) (x-t) b = 2*t - P*s := by
    have h1 := Int.emod_add_mul_ediv (x+t+b) P
    have h2 := Int.emod_add_mul_ediv (x-t+b) P
    change (x+t+b)%P - (x-t+b)%P = _
    unfold s
    rw [Int.mul_sub];omega
  have hr : 2^k*(2*t-P*s)-q*P = 2^(k+1)*t-(q+2^k*s)*P := by
    rw [Int.pow_succ]
    grind
  rw [he]
  change M^e ≤ ((2^k*(2*t-P*s)-q*P).natAbs : Int)
  rw [hr]
  exact gap hM odd ht hn k (q+2^k*s)

/-- Dividing the e+1 column bound by M^(e+1) gives a circle norm at
    least 1/M. The index e is independent of all shifts, wraps and k. -/
theorem least_column (M : Int) (D : Nat) (t : Int)
    (hM : 1 < M) (odd : M%2 = 1)
    (nz : t ≠ 0) (small : (t.natAbs : Int) < M^D) :
    ∃ e : Nat, e < D ∧ M^e ∣ t ∧ (¬ M^(e+1) ∣ t) ∧
      (∀ i ≤ e, ∀ x b : Int, num M i (x-t) b = num M i x b ∧
                            num M i (x+t) b = num M i x b) ∧
      (∀ (x b : Int) (k : Nat) (q : Int),
        M^e ≤ ((2^k*(num M (e+1) (x+t) b-num M (e+1) (x-t) b) -
            q*M^(e+1)).natAbs : Int)) := by
  have h : ¬ M^D ∣ t := by
    intro h0
    exact (by omega : ¬ M^D ≤ (t.natAbs : Int)) (divisibility_gap h0 nz)
  obtain ⟨e,he,ht,hn⟩ := first_failure M t D h
  exact ⟨e,he,ht,hn,fun _ hi _ b => residue_endpoints (earlier ht hi) b,
    shifted_gap hM odd ht hn⟩

#print axioms first_failure
#print axioms divide_two
#print axioms cancel_pow_two
#print axioms earlier
#print axioms residue_endpoints
#print axioms divisibility_gap
#print axioms gap
#print axioms shifted_gap
#print axioms least_column
end LeastColumn
