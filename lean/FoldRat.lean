module
public import FoldAverage

@[expose] public section

/-! Exact rational torus arithmetic, odd-grid permutations, and
independent block-hit inequalities for the discrete folded-seam transfer. -/
namespace FoldRat
open IntervalCut

theorem floor_le (x : Rat) : (x.floor : Rat) ≤ x :=
  Rat.floor_le x

theorem lt_floor_add_one (x : Rat) : x < (x.floor : Rat) + 1 := by
  have h := Rat.lt_floor_add_one x
  push_cast at h
  exact h

/-- Fractional part in [0, 1). -/
def frac (x : Rat) : Rat := x - (x.floor : Rat)

theorem frac_nonneg (x : Rat) : 0 ≤ frac x := by
  unfold frac
  have h := floor_le x
  grind

theorem frac_lt_one (x : Rat) : frac x < 1 := by
  unfold frac
  have h := lt_floor_add_one x
  grind

theorem floor_unique {x : Rat} {k : Int} (h1 : (k : Rat) ≤ x) (h2 : x < (k : Rat) + 1) :
    x.floor = k := by
  have f1 := floor_le x
  have f2 := lt_floor_add_one x
  have hlt1 : (x.floor : Rat) < (k : Rat) + 1 := by grind
  have hlt2 : (k : Rat) < (x.floor : Rat) + 1 := by grind
  have i1 : x.floor < k + 1 :=
    Rat.intCast_lt_intCast.mp (by push_cast; exact hlt1)
  have i2 : k < x.floor + 1 :=
    Rat.intCast_lt_intCast.mp (by push_cast; exact hlt2)
  omega

theorem floor_add_int (x : Rat) (k : Int) : (x + (k : Rat)).floor = x.floor + k := by
  apply floor_unique
  · have := floor_le x; push_cast; grind
  · have := lt_floor_add_one x; push_cast; grind

theorem frac_add_int (x : Rat) (k : Int) : frac (x + (k : Rat)) = frac x := by
  unfold frac
  rw [floor_add_int]
  push_cast
  grind

theorem frac_eq_self {x : Rat} (h0 : 0 ≤ x) (h1 : x < 1) : frac x = x := by
  unfold frac
  have hf : x.floor = 0 := floor_unique (by grind) (by grind)
  rw [hf]
  grind

theorem frac_sub_eq_int (x : Rat) : x - frac x = (x.floor : Rat) := by
  unfold frac
  grind

/-- If a + c - 2*b is an integer, then frac a + frac c - 2*frac b ∈ {-1, 0, 1}. -/
theorem frac_mod_ap {a b c : Rat} {k : Int} (h : a + c - 2 * b = (k : Rat)) :
    frac a + frac c - 2 * frac b = -1 ∨
    frac a + frac c - 2 * frac b = 0 ∨
    frac a + frac c - 2 * frac b = 1 := by
  have ha0 := frac_nonneg a; have ha1 := frac_lt_one a
  have hb0 := frac_nonneg b; have hb1 := frac_lt_one b
  have hc0 := frac_nonneg c; have hc1 := frac_lt_one c
  let m : Int := k - a.floor - c.floor + 2 * b.floor
  have hm : frac a + frac c - 2 * frac b = (m : Rat) := by
    unfold frac
    simp only [m]
    push_cast
    grind
  have hlo : (-2 : Rat) < (m : Rat) := by grind
  have hhi : (m : Rat) < (2 : Rat) := by grind
  have ilo : (-2 : Int) < m := Rat.intCast_lt_intCast.mp (by simpa using hlo)
  have ihi : m < (2 : Int) := Rat.intCast_lt_intCast.mp (by simpa using hhi)
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with h1 | h2 | h3
  · left; rw [hm, h1]; decide
  · right; left; rw [hm, h2]; decide
  · right; right; rw [hm, h3]; decide

/-- Floor of a sum with defect ≥ 8 has integer defect ≥ 2 (for w = 1). -/
theorem floor_defect_ge_two {a b c : Rat} (h : 8 ≤ a + c - 2 * b) :
    2 ≤ a.floor + c.floor - 2 * b.floor := by
  have ha := lt_floor_add_one a
  have hc := lt_floor_add_one c
  have hb := floor_le b
  have hrat : (6 : Rat) < ((a.floor + c.floor - 2 * b.floor : Int) : Rat) := by
    push_cast
    grind
  have hint : (6 : Int) < a.floor + c.floor - 2 * b.floor :=
    Rat.intCast_lt_intCast.mp (by simpa using hrat)
  omega

/-- Range of floor for 0 ≤ x < L. -/
theorem floor_range {x : Rat} {L : Nat} (h0 : 0 ≤ x) (h1 : x < (L : Rat)) :
    0 ≤ x.floor ∧ x.floor < (L : Int) := by
  have f0 := floor_le x
  have f1 := lt_floor_add_one x
  have hlo : ((-1 : Int) : Rat) < (x.floor : Rat) := by push_cast; grind
  have hhi : (x.floor : Rat) < ((L : Int) : Rat) := by push_cast; grind
  have ilo : (-1 : Int) < x.floor := Rat.intCast_lt_intCast.mp hlo
  have ihi : x.floor < (L : Int) := Rat.intCast_lt_intCast.mp hhi
  omega

/-- Rational finite sum over [0, n). -/
def rtotal (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => rtotal f n + f n

theorem rtotal_add (f : Nat → Rat) (m n : Nat) :
    rtotal f (m + n) = rtotal f m + rtotal (fun i => f (m + i)) n := by
  induction n with
  | zero => simp [rtotal]; grind
  | succ n ih =>
    rw [Nat.add_succ, rtotal, ih, rtotal]
    grind

theorem rtotal_congr (f g : Nat → Rat) (n : Nat) (h : ∀ i < n, f i = g i) :
    rtotal f n = rtotal g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rtotal]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rtotal_mono (f g : Nat → Rat) (n : Nat) (h : ∀ i < n, f i ≤ g i) :
    rtotal f n ≤ rtotal g n := by
  induction n with
  | zero => simp [rtotal]
  | succ n ih =>
    simp only [rtotal]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem rtotal_add_pointwise (f g : Nat → Rat) (n : Nat) :
    rtotal (fun i => f i + g i) n = rtotal f n + rtotal g n := by
  induction n with
  | zero => simp [rtotal]; grind
  | succ n ih =>
    simp only [rtotal, ih]
    grind

theorem rtotal_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    rtotal (fun i => c * f i) n = c * rtotal f n := by
  induction n with
  | zero => simp [rtotal]
  | succ n ih =>
    simp only [rtotal, ih]
    grind

theorem rtotal_const (c : Rat) (n : Nat) :
    rtotal (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp [rtotal]
  | succ n ih =>
    simp only [rtotal, ih]
    push_cast
    grind

theorem rtotal_of_nat (f : Nat → Nat) (n : Nat) :
    rtotal (fun i => (f i : Rat)) n = (total f n : Rat) := by
  induction n with
  | zero => simp [rtotal, total]
  | succ n ih =>
    simp only [rtotal, total, ih]
    push_cast
    rfl

/-- Indicator contribution at a single point k < n. -/
theorem rtotal_single (f : Nat → Rat) (n k : Nat) (hk : k < n) :
    rtotal (fun i => if i = k then f i else 0) n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rtotal]
    by_cases he : n = k
    · subst he
      have hz : rtotal (fun i => if i = n then f i else 0) n = 0 := by
        rw [rtotal_congr _ (fun _ => 0) n (fun i hi => by simp [Nat.ne_of_lt hi])]
        rw [rtotal_const]; simp
      rw [hz]; simp; grind
    · have hlt : k < n := by omega
      rw [ih hlt]; simp [he]; grind

theorem rtotal_swap (F : Nat → Nat → Rat) (m n : Nat) :
    rtotal (fun i => rtotal (F i) n) m = rtotal (fun j => rtotal (fun i => F i j) m) n := by
  induction m with
  | zero =>
    simp only [rtotal]
    induction n with
    | zero => rfl
    | succ n ih => simp only [rtotal, ← ih]; grind
  | succ m ih =>
    simp only [rtotal, ih, rtotal_add_pointwise]

/-- Bijection invariance of rtotal on [0, B). -/
theorem rtotal_bijection (f : Nat → Rat) {B : Nat} (g h : Nat → Nat)
    (hg : ∀ j < B, g j < B ∧ h (g j) = j)
    (hh : ∀ k < B, h k < B ∧ g (h k) = k) :
    rtotal (fun j => f (g j)) B = rtotal f B := by
  have h1 : rtotal (fun j => f (g j)) B =
      rtotal (fun j => rtotal (fun k => if k = g j then f k else 0) B) B := by
    apply rtotal_congr
    intro j hj
    exact (rtotal_single f B (g j) (hg j hj).1).symm
  rw [h1, rtotal_swap]
  apply rtotal_congr
  intro k hk
  have h2 : rtotal (fun j => if k = g j then f k else 0) B =
      rtotal (fun j => if j = h k then f k else 0) B := by
    apply rtotal_congr
    intro j hj
    by_cases he : j = h k
    · subst he
      simp [(hh k hk).2]
    · have hne : k ≠ g j := by
        intro hc
        apply he
        have := (hg j hj).2
        rw [← hc] at this
        exact this.symm
      simp [he, hne]
  rw [h2]
  exact rtotal_single (fun _ => f k) B (h k) (hh k hk).1

/-- Multiplication by 2 mod odd B is a bijection on [0, B). -/
theorem rtotal_mul_two (f : Nat → Rat) {B : Nat} (hB : 0 < B) (hodd : B % 2 = 1) :
    rtotal (fun j => f ((2 * j) % B)) B = rtotal f B := by
  apply rtotal_bijection f (fun j => (2 * j) % B) (fun k => if k % 2 = 0 then k / 2 else (k + B) / 2)
  · intro j hj
    refine ⟨Nat.mod_lt _ hB, ?_⟩
    by_cases hlt : 2 * j < B
    · rw [Nat.mod_eq_of_lt hlt]
      have hev : (2 * j) % 2 = 0 := by omega
      simp [hev]
    · have hlt2 : 2 * j - B < B := by omega
      have hmod : (2 * j) % B = 2 * j - B := by
        have h1 : (B + (2 * j - B)) % B = 2 * j - B := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        rwa [show B + (2 * j - B) = 2 * j by omega] at h1
      rw [hmod]
      have hod : (2 * j - B) % 2 ≠ 0 := by omega
      simp [hod]; omega
  · intro k hk
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      have : 2 * (k / 2) = k := by omega
      rw [this, Nat.mod_eq_of_lt hk]
    · simp only [hev, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      have : 2 * ((k + B) / 2) = k + B := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-- Multiplication by 2^a mod odd B is a bijection on [0, B). -/
theorem rtotal_mul_pow_two (f : Nat → Rat) {B : Nat} (hB : 0 < B) (hodd : B % 2 = 1) (a : Nat) :
    rtotal (fun j => f ((2^a * j) % B)) B = rtotal f B := by
  induction a generalizing f with
  | zero =>
    apply rtotal_congr
    intro j hj
    simp [Nat.mod_eq_of_lt hj]
  | succ a ih =>
    have hstep : rtotal (fun j => f ((2^(a+1) * j) % B)) B =
        rtotal (fun j => f ((2^a * ((2 * j) % B)) % B)) B := by
      apply rtotal_congr
      intro j _
      congr 1
      rw [Nat.pow_succ, Nat.mul_assoc]
      rw [Nat.mul_mod (2^a) (2 * j), Nat.mul_mod (2^a) ((2 * j) % B), Nat.mod_mod]
    rw [hstep, rtotal_mul_two (fun k => f ((2^a * k) % B)) hB hodd]
    exact ih f

/-- Negation mod B is a bijection on [0, B). -/
theorem rtotal_neg_mod (f : Nat → Rat) {B : Nat} (hB : 0 < B) :
    rtotal (fun j => f ((B - j) % B)) B = rtotal f B := by
  apply rtotal_bijection f (fun j => (B - j) % B) (fun k => (B - k) % B)
  · intro j hj
    refine ⟨Nat.mod_lt _ hB, ?_⟩
    by_cases h0 : j = 0
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega : B - j < B)]
      rw [show B - (B - j) = j by omega, Nat.mod_eq_of_lt hj]
  · intro k hk
    refine ⟨Nat.mod_lt _ hB, ?_⟩
    by_cases h0 : k = 0
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega : B - k < B)]
      rw [show B - (B - k) = k by omega, Nat.mod_eq_of_lt hk]

/-- Translation mod B is a bijection on [0, B). -/
theorem rtotal_add_mod (f : Nat → Rat) {B : Nat} (hB : 0 < B) (c : Nat) :
    rtotal (fun j => f ((j + c) % B)) B = rtotal f B := by
  have hc : c % B < B := Nat.mod_lt c hB
  apply rtotal_bijection f (fun j => (j + c) % B) (fun k => (k + (B - c % B)) % B)
  · intro j hj
    refine ⟨Nat.mod_lt _ hB, ?_⟩
    have h1 : ((j + c) % B + (B - c % B)) % B = (j + c + (B - c % B)) % B := by
      rw [Nat.add_mod ((j + c) % B), Nat.mod_mod, ← Nat.add_mod]
    have h2 : (j + c + (B - c % B)) % B = (j + c % B + (B - c % B)) % B := by
      rw [Nat.add_mod (j + c), Nat.add_mod j c]
      rw [Nat.add_mod (j + c % B), Nat.add_mod j (c % B), Nat.mod_mod]
    rw [h1, h2, show j + c % B + (B - c % B) = j + B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · intro k hk
    refine ⟨Nat.mod_lt _ hB, ?_⟩
    have h1 : ((k + (B - c % B)) % B + c) % B = (k + (B - c % B) + c) % B := by
      rw [Nat.add_mod ((k + (B - c % B)) % B), Nat.mod_mod, ← Nat.add_mod]
    have h2 : (k + (B - c % B) + c) % B = (k + (B - c % B) + c % B) % B := by
      rw [Nat.add_mod (k + (B - c % B)) c, Nat.add_mod (k + (B - c % B)) (c % B), Nat.mod_mod]
    rw [h1, h2, show k + (B - c % B) + c % B = k + B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-- Independent block hits lower-bound inequality (generalizing FoldAverage.independentBlockHits). -/
theorem independentBlockHits_le {D L U : Nat} (hD : 0 < D)
    (f : Nat → Nat → Nat) (m : Nat)
    (h : ∀ j < m, L ≤ total (f j) D * U) :
    L^m ≤ total (FoldAverage.blockHit D f m) (D^m) * U^m := by
  induction m with
  | zero => simp [FoldAverage.blockHit, total]
  | succ m ih =>
    have hm := ih (fun j hj => h j (by omega))
    have htb : total (FoldAverage.blockHit D f (m+1)) (D^(m+1)) =
        total (fun i => total (fun r => FoldAverage.blockHit D f (m+1) (i*D+r)) D) (D^m) := by
      rw [Nat.pow_succ, total_blocks]
    rw [htb]
    have hv : ∀ i < D^m, total (fun r => FoldAverage.blockHit D f (m+1) (i*D+r)) D =
        total (fun r => f m r * FoldAverage.blockHit D f m i) D := by
      intro i hi
      apply total_congr
      intro r hr
      simp only [FoldAverage.blockHit]
      rw [Nat.mul_comm i D, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hD,
        Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [total_congr _ _ _ hv]
    have hsum : ∀ i < D^m, total (fun r => f m r * FoldAverage.blockHit D f m i) D =
        total (f m) D * FoldAverage.blockHit D f m i := by
      intro i hi
      rw [total_congr _ (fun r => FoldAverage.blockHit D f m i * f m r) D
        (fun r _ => Nat.mul_comm _ _), FoldAverage.total_mul_left, Nat.mul_comm]
    rw [total_congr _ _ _ hsum, FoldAverage.total_mul_left]
    rw [Nat.pow_succ L, Nat.pow_succ U]
    calc
      L^m * L ≤ (total (FoldAverage.blockHit D f m) (D^m) * U^m) * (total (f m) D * U) :=
        Nat.mul_le_mul hm (h m (by omega))
      _ = total (f m) D * total (FoldAverage.blockHit D f m) (D^m) * (U^m * U) := by ac_rfl

end FoldRat
#print axioms FoldRat.frac_mod_ap
#print axioms FoldRat.floor_defect_ge_two
#print axioms FoldRat.rtotal_mul_pow_two
#print axioms FoldRat.independentBlockHits_le
