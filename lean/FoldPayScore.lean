module
public import FoldChart

@[expose] public section

/-! Score-defect propagation and the signed obstruction for the concrete
trimmed folded-seam automaton FoldChart.runBlock. -/
namespace FoldPayScore
open FoldRat FoldChart

/-- Exact quadratic defect identity (Odd-Grid.tex p. 3, FoldScore.quadratic_defect). -/
theorem quad_defect_id (x y z : Rat) :
    2 * (x * x + z * z - 2 * (y * y)) =
      (x - z) * (x - z) + 4 * (x + z - 2 * y) * y + (x + z - 2 * y) * (x + z - 2 * y) := by
  grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_4J0_pos : (0 : Rat) < ((4 * J0 ^ 2 : Nat) : Rat) := by
  have h : 0 < 4 * J0 ^ 2 := by unfold J0; decide
  exact_mod_cast h

theorem rat_A_star_ge_one : (1 : Rat) ≤ (A_star : Rat) := by
  have h : 1 ≤ A_star := by unfold A_star; omega
  exact_mod_cast h

theorem rat_A_star_eq : (A_star : Rat) = ((4 * J0 ^ 2 : Nat) : Rat) + 1 := by
  unfold A_star; push_cast; rfl

/-- Single-step defect when already stopped (acc defect ≥ 2) stays ≥ 2. -/
theorem step_stopped_stays {a1 a2 a3 q1 q2 q3 : Rat}
    (ha : 2 ≤ a1 + a3 - 2 * a2)
    (_hq1 : -1 / 8 < q1 ∧ q1 < 7 / 8)
    (hq2 : -1 / 8 < q2 ∧ q2 < 7 / 8)
    (_hq3 : -1 / 8 < q3 ∧ q3 < 7 / 8) :
    2 ≤ ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (q1 + 1 / 8) * (q1 + 1 / 8)) +
        ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (q3 + 1 / 8) * (q3 + 1 / 8)) -
        2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (q2 + 1 / 8) * (q2 + 1 / 8)) := by
  have hw1 : 0 ≤ (q1 + 1 / 8) * (q1 + 1 / 8) := sq_nonneg _
  have hw3 : 0 ≤ (q3 + 1 / 8) * (q3 + 1 / 8) := sq_nonneg _
  have hw2 : (q2 + 1 / 8) * (q2 + 1 / 8) < 1 := by
    have h0 : 0 < q2 + 1 / 8 := by grind
    have h1 : q2 + 1 / 8 < 1 := by grind
    have hm := Rat.mul_lt_mul_of_pos_right h1 h0
    grind
  have hA := rat_A_star_eq
  have h4J := rat_4J0_pos
  have hmulA : 2 * (A_star : Rat) ≤ (A_star : Rat) * (a1 + a3 - 2 * a2) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left ha (by have := rat_A_star_ge_one; grind : (0 : Rat) ≤ (A_star : Rat))
    grind
  have hqdef : -2 ≤ (q1 + 1 / 8) * (q1 + 1 / 8) + (q3 + 1 / 8) * (q3 + 1 / 8) -
      2 * ((q2 + 1 / 8) * (q2 + 1 / 8)) := by grind
  have hmulQ : -2 * ((4 * J0 ^ 2 : Nat) : Rat) ≤
      ((4 * J0 ^ 2 : Nat) : Rat) * ((q1 + 1 / 8) * (q1 + 1 / 8) + (q3 + 1 / 8) * (q3 + 1 / 8) -
        2 * ((q2 + 1 / 8) * (q2 + 1 / 8))) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hqdef (by grind : (0 : Rat) ≤ ((4 * J0 ^ 2 : Nat) : Rat))
    grind
  grind

/-- Once accumulator defect ≥ 2, blockScoreAux stays ≥ 2 through any equal-length suffix. -/
theorem scoreAux_stopped : ∀ (qs1 qs2 qs3 : List Rat) (a1 a2 a3 : Rat),
    qs1.length = qs2.length → qs3.length = qs2.length →
    (∀ q ∈ qs1, -1 / 8 < q ∧ q < 7 / 8) →
    (∀ q ∈ qs2, -1 / 8 < q ∧ q < 7 / 8) →
    (∀ q ∈ qs3, -1 / 8 < q ∧ q < 7 / 8) →
    2 ≤ a1 + a3 - 2 * a2 →
    2 ≤ blockScoreAux a1 qs1 + blockScoreAux a3 qs3 - 2 * blockScoreAux a2 qs2 := by
  intro qs1
  induction qs1 with
  | nil =>
    intro qs2 qs3 a1 a2 a3 h12 h32 _ _ _ ha
    cases qs2 with
    | nil =>
      cases qs3 with
      | nil => exact ha
      | cons _ _ => simp at h32
    | cons _ _ => simp at h12
  | cons q1 tl1 ih =>
    intro qs2 qs3 a1 a2 a3 h12 h32 hq1 hq2 hq3 ha
    cases qs2 with
    | nil => simp at h12
    | cons q2 tl2 =>
      cases qs3 with
      | nil => simp at h32
      | cons q3 tl3 =>
        simp only [blockScoreAux]
        apply ih tl2 tl3 _ _ _ (by simp at h12; omega) (by simp at h32; omega)
          (fun x hx => hq1 x (by simp [hx]))
          (fun x hx => hq2 x (by simp [hx]))
          (fun x hx => hq3 x (by simp [hx]))
        exact step_stopped_stays ha (hq1 q1 (by simp)) (hq2 q2 (by simp)) (hq3 q3 (by simp))

/-- Positive wrap (q1 + q3 - 2*q2 = 1) pays ≥ 2 immediately. -/
theorem step_wrap_pays {a1 a2 a3 q1 q2 q3 : Rat}
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hq2 : -1 / 8 < q2 ∧ q2 < 7 / 8)
    (hwrap : q1 + q3 - 2 * q2 = 1) :
    2 ≤ ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (q1 + 1 / 8) * (q1 + 1 / 8)) +
        ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (q3 + 1 / 8) * (q3 + 1 / 8)) -
        2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (q2 + 1 / 8) * (q2 + 1 / 8)) := by
  have hid := quad_defect_id (q1 + 1 / 8) (q2 + 1 / 8) (q3 + 1 / 8)
  have he : (q1 + 1 / 8) + (q3 + 1 / 8) - 2 * (q2 + 1 / 8) = 1 := by grind
  rw [he] at hid
  have hsq : 0 ≤ ((q1 + 1 / 8) - (q3 + 1 / 8)) * ((q1 + 1 / 8) - (q3 + 1 / 8)) := sq_nonneg _
  have hdef : 1 / 2 ≤ (q1 + 1 / 8) * (q1 + 1 / 8) + (q3 + 1 / 8) * (q3 + 1 / 8) -
      2 * ((q2 + 1 / 8) * (q2 + 1 / 8)) := by grind
  have h4J_ge : (4 : Rat) ≤ ((4 * J0 ^ 2 : Nat) : Rat) := by
    have : 4 ≤ 4 * J0 ^ 2 := by unfold J0; decide
    exact_mod_cast this
  have hA0 : 0 ≤ (A_star : Rat) * (a1 + a3 - 2 * a2) :=
    Rat.mul_nonneg (by have := rat_A_star_ge_one; grind) ha
  have hmul : 2 ≤ ((4 * J0 ^ 2 : Nat) : Rat) * ((q1 + 1 / 8) * (q1 + 1 / 8) +
      (q3 + 1 / 8) * (q3 + 1 / 8) - 2 * ((q2 + 1 / 8) * (q2 + 1 / 8))) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hdef (by grind : (0 : Rat) ≤ ((4 * J0 ^ 2 : Nat) : Rat))
    grind
  grind

/-- Zero defect with separation |q1 - q3| ≥ d pays ≥ 2 * J0^2 * d^2. -/
theorem step_zero_pays {a1 a2 a3 q1 q2 q3 d : Rat}
    (ha : 0 ≤ a1 + a3 - 2 * a2) (hd : 0 ≤ d)
    (hzero : q1 + q3 - 2 * q2 = 0)
    (hsep : d ≤ q1 - q3 ∨ d ≤ q3 - q1) :
    (a1 + a3 - 2 * a2) + ((2 * J0 ^ 2 : Nat) : Rat) * (d * d) ≤
      ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (q1 + 1 / 8) * (q1 + 1 / 8)) +
      ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (q3 + 1 / 8) * (q3 + 1 / 8)) -
      2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (q2 + 1 / 8) * (q2 + 1 / 8)) := by
  have hid := quad_defect_id (q1 + 1 / 8) (q2 + 1 / 8) (q3 + 1 / 8)
  have he : (q1 + 1 / 8) + (q3 + 1 / 8) - 2 * (q2 + 1 / 8) = 0 := by grind
  rw [he] at hid
  have hsq : d * d ≤ (q1 - q3) * (q1 - q3) := by
    rcases hsep with h1 | h2
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 hd) (Rat.mul_le_mul_of_nonneg_right h1 (by grind))
    · have hm := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 hd) (Rat.mul_le_mul_of_nonneg_right h2 (by grind))
      have heq : (q3 - q1) * (q3 - q1) = (q1 - q3) * (q1 - q3) := by grind
      grind
  have hdef : d * d / 2 ≤ (q1 + 1 / 8) * (q1 + 1 / 8) + (q3 + 1 / 8) * (q3 + 1 / 8) -
      2 * ((q2 + 1 / 8) * (q2 + 1 / 8)) := by grind
  have hA1 : a1 + a3 - 2 * a2 ≤ (A_star : Rat) * (a1 + a3 - 2 * a2) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right rat_A_star_ge_one ha
    grind
  have h4J := rat_4J0_pos
  have hmul := Rat.mul_le_mul_of_nonneg_left hdef (by grind : (0 : Rat) ≤ ((4 * J0 ^ 2 : Nat) : Rat))
  have hcast : ((4 * J0 ^ 2 : Nat) : Rat) * (d * d / 2) = ((2 * J0 ^ 2 : Nat) : Rat) * (d * d) := by
    have hn : 4 * J0 ^ 2 = 2 * (2 * J0 ^ 2) := by omega
    have hr : ((4 * J0 ^ 2 : Nat) : Rat) = 2 * ((2 * J0 ^ 2 : Nat) : Rat) := by
      rw [hn]; push_cast; rfl
    grind
  grind

/-- Zero defect with |q1 - q3| ≥ 1/J0 pays ≥ 2 immediately. -/
theorem step_gap_pays {a1 a2 a3 q1 q2 q3 : Rat}
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hzero : q1 + q3 - 2 * q2 = 0)
    (hsep : 1 / (J0 : Rat) ≤ q1 - q3 ∨ 1 / (J0 : Rat) ≤ q3 - q1) :
    2 ≤ ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (q1 + 1 / 8) * (q1 + 1 / 8)) +
        ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (q3 + 1 / 8) * (q3 + 1 / 8)) -
        2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (q2 + 1 / 8) * (q2 + 1 / 8)) := by
  have hJpos : (0 : Rat) < (J0 : Rat) := by exact_mod_cast (by unfold J0; decide : 0 < J0)
  have hd : 0 ≤ 1 / (J0 : Rat) := by
    apply Classical.byContradiction
    intro hneg
    have hlt : 1 / (J0 : Rat) < 0 := by grind
    have hm := Rat.mul_lt_mul_of_pos_right hlt hJpos
    have hne : (J0 : Rat) ≠ 0 := by grind
    grind
  have hstep := step_zero_pays ha hd hzero hsep
  have heq : ((2 * J0 ^ 2 : Nat) : Rat) * ((1 / (J0 : Rat)) * (1 / (J0 : Rat))) = 2 := by
    have hne : (J0 : Rat) ≠ 0 := by grind
    have hc : ((2 * J0 ^ 2 : Nat) : Rat) = 2 * (J0 : Rat) * (J0 : Rat) := by
      push_cast; grind
    rw [hc]; grind
  grind

-- ============================================================
-- SIGNED OBSTRUCTION FOR runBlock (Folded-Seam.tex p. 4)
-- ============================================================

/-- Remaining inputs have ordinary sum ≡ 1/2 (mod 1) at every coordinate < n. -/
def ModHalfSum (W1 W2 W3 : Nat → Rat) (n : Nat) : Prop :=
  ∀ i < n, ∃ k : Int, W1 i + W2 i + W3 i = (k : Rat) + 1 / 2

theorem m_floor_ge_gp (p : Rat) : g_c * p / 2 ≤ m_floor p :=
  rat_le_max_left _ _

theorem C_cap_le_bp (p : Rat) : C_cap p ≤ 1 / 2 + b_c * p / 2 :=
  rat_min_le_left _ _

theorem enlarged_floor_ge_gp {p : Rat} (hp : p_star ≤ p) : g_c * p / 2 ≤ -d1 := by
  unfold g_c d1 p_star at *; grind

theorem enlarged_cap_le_bp {p : Rat} (hp : p_star ≤ p) : 3 / 4 + d2 ≤ 1 / 2 + b_c * p / 2 := by
  unfold b_c d2 p_star at *; grind

/-- Key arithmetic core of the signed obstruction:
m1 + m2 + m3 ≥ 0, c1 + c2 + c3 ≤ 3/2, m_i < q_i < c_i, q1+q2+q3 ≡ 1/2 (mod 1)
forces q1+q2+q3 = 1/2 and every q_i < m_i + 1/2 and ZL(q1)+ZL(q2)+ZL(q3) = 0. -/
theorem signed_step_forces_low {m1 m2 m3 c1 c2 c3 q1 q2 q3 : Rat} {k : Int}
    (hm : 0 ≤ m1 + m2 + m3) (hc : c1 + c2 + c3 ≤ 3 / 2)
    (hl1 : m1 < q1) (hl2 : m2 < q2) (hl3 : m3 < q3)
    (hu1 : q1 < c1) (hu2 : q2 < c2) (hu3 : q3 < c3)
    (hsum : q1 + q2 + q3 = (k : Rat) + 1 / 2) :
    q1 + q2 + q3 = 1 / 2 ∧
    q1 < m1 + 1 / 2 ∧ q2 < m2 + 1 / 2 ∧ q3 < m3 + 1 / 2 ∧
    ZL q1 + ZL q2 + ZL q3 = 0 := by
  have hk_lo : (-1 : Rat) < (k : Rat) := by grind
  have hk_hi : (k : Rat) < (1 : Rat) := by grind
  have ik_lo : (-1 : Int) < k := Rat.intCast_lt_intCast.mp (by simpa using hk_lo)
  have ik_hi : k < (1 : Int) := Rat.intCast_lt_intCast.mp (by simpa using hk_hi)
  have hk0 : k = 0 := by omega
  subst hk0
  unfold ZL
  grind

theorem liftFrom_mod_int (lo x : Rat) : ∃ k : Int, liftFrom lo x = x + (k : Rat) := by
  refine ⟨-(x - lo).floor, ?_⟩
  unfold liftFrom frac
  push_cast
  grind

theorem modHalfSum_shiftL {W1 W2 W3 : Nat → Rat} {z1 z2 z3 : Rat} {n : Nat}
    (hW : ModHalfSum W1 W2 W3 (n + 1)) (hz : z1 + z2 + z3 = 0) :
    ModHalfSum (tailL z1 (shift1 W1)) (tailL z2 (shift1 W2)) (tailL z3 (shift1 W3)) n := by
  intro i hi
  obtain ⟨k, hk⟩ := hW (i + 1) (by omega)
  refine ⟨k, ?_⟩
  unfold tailL shift1
  have h0 : beta i * z1 + beta i * z2 + beta i * z3 = beta i * (z1 + z2 + z3) := by grind
  rw [hz] at h0
  grind

/-- Extract the recorded phase, bounds, and L-branch continuation from any accepted runBlock (n+2). -/
theorem signed_extract_step {n : Nat} {p : Rat} {W : Nat → Rat} {qs : List Rat}
    (hn : 1 ≤ n) (hp : InStateI p) (hrun : runBlock (n + 1) p W = some qs) :
    ∃ (m c q : Rat),
      g_c * p / 2 ≤ m ∧ c ≤ 1 / 2 + b_c * p / 2 ∧
      m < q ∧ q < c ∧ (∃ k : Int, q = W 0 + (k : Rat)) ∧
      (q < m + 1 / 2 → ∃ tl, runBlock n (ZL q) (tailL (ZL q) (shift1 W)) = some tl ∧ InStateI (ZL q)) := by
  have helperOrd : ∀ (m0 c0 : Rat) (checkRet : Bool),
      g_c * p / 2 ≤ m0 → c0 ≤ 1 / 2 + b_c * p / 2 →
      -1 / 12 ≤ m0 → m0 ≤ 11 / 240 → c0 ≤ 3 / 4 →
      stepOrd m0 c0 W checkRet n (runBlock n) = some qs →
      ∃ (m c q : Rat),
        g_c * p / 2 ≤ m ∧ c ≤ 1 / 2 + b_c * p / 2 ∧
        m < q ∧ q < c ∧ (∃ k : Int, q = W 0 + (k : Rat)) ∧
        (q < m + 1 / 2 → ∃ tl, runBlock n (ZL q) (tailL (ZL q) (shift1 W)) = some tl ∧ InStateI (ZL q)) := by
    intro m0 c0 checkRet hmg hcb hMge hMle hCle hst
    unfold stepOrd at hst
    dsimp only at hst
    split at hst
    · rename_i hcond
      split at hst
      · cases hrec : runBlock n (ZL (liftFrom m0 (W 0))) (tailL (ZL (liftFrom m0 (W 0))) (shift1 W)) with
        | none => rw [hrec] at hst; simp at hst
        | some tl =>
          have hc := of_decide_eq_true hcond
          have hmr := rat_min_le_right (m0 + 1 / 2) c0
          obtain ⟨_, hz⟩ := ord_L_range hMge hMle hCle hc
          refine ⟨m0, c0, liftFrom m0 (W 0), hmg, hcb, by unfold eta at hc; grind,
            by unfold eta at hc; grind, liftFrom_mod_int m0 (W 0), fun _ => ⟨tl, hrec, hz⟩⟩
      · contradiction
    · split at hst
      · rename_i _ hcond
        have hc := of_decide_eq_true hcond
        refine ⟨m0, c0, liftFrom m0 (W 0), hmg, hcb, by unfold eta at hc; grind,
          by unfold eta at hc; grind, liftFrom_mod_int m0 (W 0), fun hlt => by unfold eta at hc; grind⟩
      · contradiction
  match n with
  | 0 => omega
  | 1 =>
    unfold runBlock at hrun
    exact helperOrd (m_floor p) (C_cap p) false (m_floor_ge_gp p) (C_cap_le_bp p)
      (m_floor_ge hp) (m_floor_le hp) (C_cap_le p) hrun
  | 2 =>
    unfold runBlock at hrun
    exact helperOrd (m_floor p) (C_cap p) false (m_floor_ge_gp p) (C_cap_le_bp p)
      (m_floor_ge hp) (m_floor_le hp) (C_cap_le p) hrun
  | m + 3 =>
    unfold runBlock at hrun
    dsimp only at hrun
    split at hrun
    · exact helperOrd (m_floor p) (C_cap p) true (m_floor_ge_gp p) (C_cap_le_bp p)
        (m_floor_ge hp) (m_floor_le hp) (C_cap_le p) hrun
    · rename_i hnotlt
      have hpge : p_star ≤ p := by
        have : ¬ (p < p_star) := fun h => hnotlt (decide_eq_true h)
        grind
      have hmg := enlarged_floor_ge_gp hpge
      have hcb := enlarged_cap_le_bp hpge
      split at hrun
      · -- Direct L
        rename_i hcond
        split at hrun
        · cases hrec : runBlock (m + 3) (ZL (liftFrom (-d1) (W 0))) (tailL (ZL (liftFrom (-d1) (W 0))) (shift1 W)) with
          | none => rw [hrec] at hrun; simp at hrun
          | some tl =>
            have hc := of_decide_eq_true hcond
            obtain ⟨_, hz⟩ := directL_range hc
            refine ⟨-d1, 3 / 4 + d2, liftFrom (-d1) (W 0), hmg, hcb,
              by unfold d1 eta at *; grind, by unfold d2 eta at *; grind,
              liftFrom_mod_int (-d1) (W 0), fun _ => ⟨tl, hrec, hz⟩⟩
        · contradiction
      · -- Seam, Ord H, Restricted H all have q > 486/1000 = -d1 + 1/2!
        split at hrun
        · rename_i _ hcond
          have hc := of_decide_eq_true hcond
          refine ⟨-d1, 3 / 4 + d2, liftFrom (-d1) (W 0), hmg, hcb,
            by unfold d1 eta at *; grind, by unfold d2 eta at *; grind,
            liftFrom_mod_int (-d1) (W 0), fun hlt => by unfold d1 eta at *; grind⟩
        · split at hrun
          · rename_i _ _ hcond
            have hc := of_decide_eq_true hcond
            refine ⟨-d1, 3 / 4 + d2, liftFrom (-d1) (W 0), hmg, hcb,
              by unfold d1 eta at *; grind, by unfold d2 eta at *; grind,
              liftFrom_mod_int (-d1) (W 0), fun hlt => by unfold d1 eta at *; grind⟩
          · split at hrun
            · rename_i _ _ _ hcond
              have hc := of_decide_eq_true hcond
              refine ⟨-d1, 3 / 4 + d2, liftFrom (-d1) (W 0), hmg, hcb,
                by unfold d1 eta at *; grind, by unfold d2 eta at *; grind,
                liftFrom_mod_int (-d1) (W 0), fun hlt => by unfold d1 eta at *; grind⟩
            · contradiction

/-- THE SIGNED OBSTRUCTION (Folded-Seam.tex p. 4):
Three accepted continuations of length n ≥ 1 with ∑ p_i ≤ 0 and remaining
input sum ≡ 1/2 (mod 1) are impossible. -/
theorem signed_obstruction : ∀ (n : Nat), 1 ≤ n →
    ∀ (p1 p2 p3 : Rat) (W1 W2 W3 : Nat → Rat) (qs1 qs2 qs3 : List Rat),
    InStateI p1 → InStateI p2 → InStateI p3 →
    p1 + p2 + p3 ≤ 0 →
    ModHalfSum W1 W2 W3 n →
    runBlock n p1 W1 = some qs1 →
    runBlock n p2 W2 = some qs2 →
    runBlock n p3 W3 = some qs3 → False := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ p1 p2 p3 W1 W2 W3 qs1 qs2 qs3 hp1 hp2 hp3 hpsum hW hr1 hr2 hr3
    cases n with
    | zero =>
      -- Terminal row n = 1: q_i ∈ (0.08, 0.12), so q1 + q2 + q3 ∈ (0.24, 0.36), cannot be k + 1/2!
      unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
      split at hr1
      · split at hr2
        · split at hr3
          · rename_i hc1 hc2 hc3
            have h1 := of_decide_eq_true hc1
            have h2 := of_decide_eq_true hc2
            have h3 := of_decide_eq_true hc3
            obtain ⟨k0, hk0⟩ := hW 0 (by omega)
            obtain ⟨k1, hk1⟩ := liftFrom_mod_int (8 / 100) (W1 0)
            obtain ⟨k2, hk2⟩ := liftFrom_mod_int (8 / 100) (W2 0)
            obtain ⟨k3, hk3⟩ := liftFrom_mod_int (8 / 100) (W3 0)
            let K : Int := k0 + k1 + k2 + k3
            have hsum : liftFrom (8 / 100) (W1 0) + liftFrom (8 / 100) (W2 0) + liftFrom (8 / 100) (W3 0) =
                (K : Rat) + 1 / 2 := by
              simp only [K]; push_cast; grind
            have hlo : (-1 : Rat) < (K : Rat) := by unfold eta at h1 h2 h3; grind
            have hhi : (K : Rat) < (0 : Rat) := by unfold eta at h1 h2 h3; grind
            have ilo : (-1 : Int) < K := Rat.intCast_lt_intCast.mp (by simpa using hlo)
            have ihi : K < (0 : Int) := Rat.intCast_lt_intCast.mp (by simpa using hhi)
            omega
          · contradiction
        · contradiction
      · contradiction
    | succ m =>
      obtain ⟨m1, c1, q1, hmg1, hcb1, hl1, hu1, ⟨k1, hk1⟩, hcont1⟩ :=
        signed_extract_step (by omega) hp1 hr1
      obtain ⟨m2, c2, q2, hmg2, hcb2, hl2, hu2, ⟨k2, hk2⟩, hcont2⟩ :=
        signed_extract_step (by omega) hp2 hr2
      obtain ⟨m3, c3, q3, hmg3, hcb3, hl3, hu3, ⟨k3, hk3⟩, hcont3⟩ :=
        signed_extract_step (by omega) hp3 hr3
      have hm : 0 ≤ m1 + m2 + m3 := by unfold g_c at hmg1 hmg2 hmg3; grind
      have hc : c1 + c2 + c3 ≤ 3 / 2 := by unfold b_c at hcb1 hcb2 hcb3; grind
      obtain ⟨k0, hk0⟩ := hW 0 (by omega)
      have hqsum : q1 + q2 + q3 = ((k0 + k1 + k2 + k3 : Int) : Rat) + 1 / 2 := by
        push_cast; grind
      obtain ⟨_, hlt1, hlt2, hlt3, hz0⟩ :=
        signed_step_forces_low hm hc hl1 hl2 hl3 hu1 hu2 hu3 hqsum
      obtain ⟨tl1, htl1, hz1⟩ := hcont1 hlt1
      obtain ⟨tl2, htl2, hz2⟩ := hcont2 hlt2
      obtain ⟨tl3, htl3, hz3⟩ := hcont3 hlt3
      exact ih (by omega) (ZL q1) (ZL q2) (ZL q3)
        (tailL (ZL q1) (shift1 W1)) (tailL (ZL q2) (shift1 W2)) (tailL (ZL q3) (shift1 W3))
        tl1 tl2 tl3 hz1 hz2 hz3 (by grind) (modHalfSum_shiftL hW hz0) htl1 htl2 htl3

/-- Signed obstruction starting from a forced ordinary step (used after low/high fold). -/
theorem signed_obstruction_stepOrd {n : Nat} (hn : 1 ≤ n)
    {p1 p2 p3 m1 m2 m3 c1 c2 c3 : Rat} {W1 W2 W3 : Nat → Rat}
    {cr1 cr2 cr3 : Bool} {qs1 qs2 qs3 : List Rat}
    (hpsum : p1 + p2 + p3 ≤ 0)
    (hmg1 : g_c * p1 / 2 ≤ m1) (hmg2 : g_c * p2 / 2 ≤ m2) (hmg3 : g_c * p3 / 2 ≤ m3)
    (hcb1 : c1 ≤ 1 / 2 + b_c * p1 / 2) (hcb2 : c2 ≤ 1 / 2 + b_c * p2 / 2) (hcb3 : c3 ≤ 1 / 2 + b_c * p3 / 2)
    (hMge1 : -1 / 12 ≤ m1) (hMle1 : m1 ≤ 11 / 240) (hCle1 : c1 ≤ 3 / 4)
    (hMge2 : -1 / 12 ≤ m2) (hMle2 : m2 ≤ 11 / 240) (hCle2 : c2 ≤ 3 / 4)
    (hMge3 : -1 / 12 ≤ m3) (hMle3 : m3 ≤ 11 / 240) (hCle3 : c3 ≤ 3 / 4)
    (hW : ModHalfSum W1 W2 W3 (n + 1))
    (hs1 : stepOrd m1 c1 W1 cr1 n (runBlock n) = some qs1)
    (hs2 : stepOrd m2 c2 W2 cr2 n (runBlock n) = some qs2)
    (hs3 : stepOrd m3 c3 W3 cr3 n (runBlock n) = some qs3) : False := by
  have ext : ∀ (m0 c0 : Rat) (W : Nat → Rat) (cr : Bool) (qs : List Rat),
      -1 / 12 ≤ m0 → m0 ≤ 11 / 240 → c0 ≤ 3 / 4 →
      stepOrd m0 c0 W cr n (runBlock n) = some qs →
      ∃ q : Rat, m0 < q ∧ q < c0 ∧ (∃ k : Int, q = W 0 + (k : Rat)) ∧
        (q < m0 + 1 / 2 → ∃ tl, runBlock n (ZL q) (tailL (ZL q) (shift1 W)) = some tl ∧ InStateI (ZL q)) := by
    intro m0 c0 W cr qs hMge hMle hCle hst
    unfold stepOrd at hst; dsimp only at hst
    split at hst
    · rename_i hcond
      split at hst
      · cases hrec : runBlock n (ZL (liftFrom m0 (W 0))) (tailL (ZL (liftFrom m0 (W 0))) (shift1 W)) with
        | none => rw [hrec] at hst; simp at hst
        | some tl =>
          have hc := of_decide_eq_true hcond
          have hmr := rat_min_le_right (m0 + 1 / 2) c0
          obtain ⟨_, hz⟩ := ord_L_range hMge hMle hCle hc
          exact ⟨liftFrom m0 (W 0), by unfold eta at hc; grind, by unfold eta at hc; grind,
            liftFrom_mod_int m0 (W 0), fun _ => ⟨tl, hrec, hz⟩⟩
      · contradiction
    · split at hst
      · rename_i _ hcond
        have hc := of_decide_eq_true hcond
        exact ⟨liftFrom m0 (W 0), by unfold eta at hc; grind, by unfold eta at hc; grind,
          liftFrom_mod_int m0 (W 0), fun hlt => by unfold eta at hc; grind⟩
      · contradiction
  obtain ⟨q1, hl1, hu1, ⟨k1, hk1⟩, hcont1⟩ := ext m1 c1 W1 cr1 qs1 hMge1 hMle1 hCle1 hs1
  obtain ⟨q2, hl2, hu2, ⟨k2, hk2⟩, hcont2⟩ := ext m2 c2 W2 cr2 qs2 hMge2 hMle2 hCle2 hs2
  obtain ⟨q3, hl3, hu3, ⟨k3, hk3⟩, hcont3⟩ := ext m3 c3 W3 cr3 qs3 hMge3 hMle3 hCle3 hs3
  have hm : 0 ≤ m1 + m2 + m3 := by unfold g_c at hmg1 hmg2 hmg3; grind
  have hc : c1 + c2 + c3 ≤ 3 / 2 := by unfold b_c at hcb1 hcb2 hcb3; grind
  obtain ⟨k0, hk0⟩ := hW 0 (by omega)
  have hqsum : q1 + q2 + q3 = ((k0 + k1 + k2 + k3 : Int) : Rat) + 1 / 2 := by push_cast; grind
  obtain ⟨_, hlt1, hlt2, hlt3, hz0⟩ :=
    signed_step_forces_low hm hc hl1 hl2 hl3 hu1 hu2 hu3 hqsum
  obtain ⟨tl1, htl1, hz1⟩ := hcont1 hlt1
  obtain ⟨tl2, htl2, hz2⟩ := hcont2 hlt2
  obtain ⟨tl3, htl3, hz3⟩ := hcont3 hlt3
  exact signed_obstruction n hn (ZL q1) (ZL q2) (ZL q3)
    (tailL (ZL q1) (shift1 W1)) (tailL (ZL q2) (shift1 W2)) (tailL (ZL q3) (shift1 W3))
    tl1 tl2 tl3 hz1 hz2 hz3 (by grind) (modHalfSum_shiftL hW hz0) htl1 htl2 htl3

end FoldPayScore
#print axioms FoldPayScore.scoreAux_stopped
#print axioms FoldPayScore.step_wrap_pays
#print axioms FoldPayScore.step_gap_pays
#print axioms FoldPayScore.signed_obstruction
#print axioms FoldPayScore.signed_obstruction_stepOrd
