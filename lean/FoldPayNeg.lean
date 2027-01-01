module
public import FoldPayScore

@[expose] public section

/-! Helpers and negative-carry impossibility lemmas for FoldPay:
    ordinary, negative angular carry, seam middle, seam endpoint, and restricted D-R-D. -/
namespace FoldPayNeg
open FoldRat FoldChart FoldPayScore

def IsAP (W1 W2 W3 : Nat → Rat) : Prop :=
  ∀ i, ∃ k : Int, W1 i + W3 i - 2 * W2 i = (k : Rat)

def Close3 (x1 x2 x3 d : Rat) : Prop :=
  (-d < x1 - x2 ∧ x1 - x2 < d) ∧
  (-d < x2 - x3 ∧ x2 - x3 < d) ∧
  (-d < x1 - x3 ∧ x1 - x3 < d)

def SameSidePStar (p1 p2 p3 : Rat) : Prop :=
  (p1 < p_star ∧ p2 < p_star ∧ p3 < p_star) ∨
  (p_star ≤ p1 ∧ p_star ≤ p2 ∧ p_star ≤ p3)

theorem int_lt_of_rat_lt {a b : Int} (h : (a : Rat) < (b : Rat)) : a < b :=
  Rat.intCast_lt_intCast.mp h

theorem liftFrom_sub_int (lo x : Rat) : ∃ k : Int, liftFrom lo x - x = (k : Rat) := by
  unfold liftFrom frac
  refine ⟨-((x - lo).floor), ?_⟩
  push_cast; grind

theorem liftFrom_add_int (lo x : Rat) (m : Int) :
    liftFrom lo (x + (m : Rat)) = liftFrom lo x := by
  unfold liftFrom
  have h : x + (m : Rat) - lo = (x - lo) + (m : Rat) := by grind
  rw [h, frac_add_int]

theorem isSheetZero_add_int (r w u : Rat) (m : Int) :
    isSheetZero r (w + (m : Rat)) u = isSheetZero r w u := by
  unfold isSheetZero; dsimp only
  have h : w + (m : Rat) + beta1 * (2 / 3 + 2 * r) - (B_c - 2 * A_c - j_c + b_c * r + u / 2) =
      (w + beta1 * (2 / 3 + 2 * r) - (B_c - 2 * A_c - j_c + b_c * r + u / 2)) + (m : Rat) := by grind
  rw [h, frac_add_int]

theorem liftFrom_ap_int {lo1 lo2 lo3 x1 x2 x3 : Rat}
    (hx : ∃ k : Int, x1 + x3 - 2 * x2 = (k : Rat)) :
    ∃ k : Int, liftFrom lo1 x1 + liftFrom lo3 x3 - 2 * liftFrom lo2 x2 = (k : Rat) := by
  obtain ⟨k0, hk0⟩ := hx
  obtain ⟨k1, hk1⟩ := liftFrom_sub_int lo1 x1
  obtain ⟨k2, hk2⟩ := liftFrom_sub_int lo2 x2
  obtain ⟨k3, hk3⟩ := liftFrom_sub_int lo3 x3
  refine ⟨k0 + k1 + k3 - 2 * k2, ?_⟩
  push_cast; grind

theorem ap_int_cases {q1 q2 q3 : Rat}
    (h1 : -1 / 8 < q1 ∧ q1 < 7 / 8)
    (h2 : -1 / 8 < q2 ∧ q2 < 7 / 8)
    (h3 : -1 / 8 < q3 ∧ q3 < 7 / 8)
    (hint : ∃ k : Int, q1 + q3 - 2 * q2 = (k : Rat)) :
    q1 + q3 - 2 * q2 = -1 ∨ q1 + q3 - 2 * q2 = 0 ∨ q1 + q3 - 2 * q2 = 1 := by
  obtain ⟨k, hk⟩ := hint
  have hklo : (-2 : Int) < k := int_lt_of_rat_lt (by simpa using (by grind : (-2 : Rat) < (k : Rat)))
  have hkhi : k < (2 : Int) := int_lt_of_rat_lt (by simpa using (by grind : (k : Rat) < (2 : Rat)))
  have hc : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl | rfl
  · left; simpa using hk
  · right; left; simpa using hk
  · right; right; simpa using hk

theorem C_cap_le_m_floor_add (p : Rat) : C_cap p ≤ m_floor p + 3 / 4 := by
  unfold C_cap m_floor b_c g_c
  change min (1 / 2 + 19 / 16 * p / 2) (3 / 4) ≤ max (-1 / 6 * p / 2) (min (19 / 16 * p / 2 - 1 / 4) 0) + 3 / 4
  have h1 := rat_min_le_left (1 / 2 + 19 / 16 * p / 2) (3 / 4)
  have h2 := rat_min_le_right (1 / 2 + 19 / 16 * p / 2) (3 / 4)
  have h3 := rat_le_max_left (-1 / 6 * p / 2) (min (19 / 16 * p / 2 - 1 / 4) 0)
  have h4 := rat_le_max_right (-1 / 6 * p / 2) (min (19 / 16 * p / 2 - 1 / 4) 0)
  have h5 : min (19 / 16 * p / 2 - 1 / 4) 0 = 19 / 16 * p / 2 - 1 / 4 ∨
      min (19 / 16 * p / 2 - 1 / 4) 0 = 0 := by
    by_cases h : 19 / 16 * p / 2 - 1 / 4 ≤ 0
    · left; change (if 19 / 16 * p / 2 - 1 / 4 ≤ 0 then _ else _) = _; simp [h]
    · right; change (if 19 / 16 * p / 2 - 1 / 4 ≤ 0 then _ else _) = _; simp [h]
  rcases h5 with h5 | h5 <;> grind

theorem m_floor_lip_pair {p1 p2 d : Rat} (_hd : 0 ≤ d)
    (hp : -d < p1 - p2 ∧ p1 - p2 < d) :
    -(19 / 32 * d) < m_floor p1 - m_floor p2 ∧ m_floor p1 - m_floor p2 < 19 / 32 * d := by
  unfold m_floor g_c b_c
  change -(19 / 32 * d) < max (-1 / 6 * p1 / 2) (min (19 / 16 * p1 / 2 - 1 / 4) 0) -
      max (-1 / 6 * p2 / 2) (min (19 / 16 * p2 / 2 - 1 / 4) 0) ∧
    max (-1 / 6 * p1 / 2) (min (19 / 16 * p1 / 2 - 1 / 4) 0) -
      max (-1 / 6 * p2 / 2) (min (19 / 16 * p2 / 2 - 1 / 4) 0) < 19 / 32 * d
  have hle : ∀ (a b c e : Rat),
      (-(19 / 32 * d) < a - c ∧ a - c < 19 / 32 * d) →
      (-(19 / 32 * d) < b - e ∧ b - e < 19 / 32 * d) →
      -(19 / 32 * d) < max a b - max c e ∧ max a b - max c e < 19 / 32 * d := by
    intro a b c e h1 h2
    change -(19 / 32 * d) < (if a ≤ b then b else a) - (if c ≤ e then e else c) ∧ _
    split <;> split <;> grind
  have hmin : ∀ (a b c e : Rat),
      (-(19 / 32 * d) < a - c ∧ a - c < 19 / 32 * d) →
      (-(19 / 32 * d) < b - e ∧ b - e < 19 / 32 * d) →
      -(19 / 32 * d) < min a b - min c e ∧ min a b - min c e < 19 / 32 * d := by
    intro a b c e h1 h2
    change -(19 / 32 * d) < (if a ≤ b then a else b) - (if c ≤ e then c else e) ∧ _
    split <;> split <;> grind
  have h0 : 0 < d := by grind
  apply hle
  · grind
  · apply hmin <;> grind

theorem m_floor_close3 {p1 p2 p3 : Rat}
    (hc : Close3 p1 p2 p3 (10 / (J0 : Rat))) :
    Close3 (m_floor p1) (m_floor p2) (m_floor p3) (6 / (J0 : Rat)) := by
  have hJpos : (0 : Rat) < (J0 : Rat) := by exact_mod_cast (by unfold J0; decide : 0 < J0)
  have hd : 0 ≤ 10 / (J0 : Rat) := by
    have hinv : 0 ≤ 1 / (J0 : Rat) := by
      apply Classical.byContradiction; intro hn
      have hlt : 1 / (J0 : Rat) < 0 := by grind
      have hm := Rat.mul_lt_mul_of_pos_right hlt hJpos
      have hne : (J0 : Rat) ≠ 0 := by grind
      grind
    grind
  have h12 := m_floor_lip_pair hd hc.1
  have h23 := m_floor_lip_pair hd hc.2.1
  have h13 := m_floor_lip_pair hd hc.2.2
  have hle : 19 / 32 * (10 / (J0 : Rat)) ≤ 6 / (J0 : Rat) := by grind
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

theorem invJ0_lt_eta : (120 : Rat) / (J0 : Rat) < eta := by
  unfold eta J0
  have hnat : (120 * 10000000000 : Nat) < 10000000000000 := by decide
  have h : (120 : Rat) * (10000000000 : Rat) < (10000000000000 : Rat) := by exact_mod_cast hnat
  have hJ : (0 : Rat) < (10000000000000 : Rat) := by exact_mod_cast (by decide : 0 < 10000000000000)
  have hne : (10000000000000 : Rat) ≠ 0 := by grind
  apply Classical.byContradiction; intro hn
  have hge : 1 / (10000000000 : Rat) ≤ 120 / (10000000000000 : Rat) := by grind
  have hm := Rat.mul_le_mul_of_nonneg_right hge (by grind : (0 : Rat) ≤ (10000000000000 : Rat))
  grind

-- IsAP / ModHalfSum transport lemmas
theorem isAP_tailL {W1 W2 W3 : Nat → Rat} {z1 z2 z3 : Rat}
    (hW : IsAP W1 W2 W3) (hz : z1 + z3 - 2 * z2 = 0) :
    IsAP (tailL z1 (shift1 W1)) (tailL z2 (shift1 W2)) (tailL z3 (shift1 W3)) := by
  intro i; obtain ⟨k, hk⟩ := hW (i + 1); refine ⟨k, ?_⟩; unfold tailL shift1; grind

theorem isAP_tailH {W1 W2 W3 : Nat → Rat} {z1 z2 z3 : Rat}
    (hW : IsAP W1 W2 W3) (hz : z1 + z3 - 2 * z2 = 0) :
    IsAP (tailH z1 (shift1 W1)) (tailH z2 (shift1 W2)) (tailH z3 (shift1 W3)) := by
  intro i; obtain ⟨k, hk⟩ := hW (i + 1); refine ⟨-2 * k, ?_⟩; unfold tailH shift1; push_cast; grind

theorem isAP_tailLowFold {W1 W2 W3 : Nat → Rat} {r1 r2 r3 u1 u2 u3 : Rat}
    (hW : IsAP W1 W2 W3) (hr : r1 + r3 - 2 * r2 = 0) (hu : u1 + u3 - 2 * u2 = 0) :
    IsAP (tailLowFold r1 (seamXD r1 u1) W1) (tailLowFold r2 (seamXD r2 u2) W2)
      (tailLowFold r3 (seamXD r3 u3) W3) := by
  intro i; obtain ⟨k, hk⟩ := hW (i + 2); refine ⟨k, ?_⟩; unfold tailLowFold seamXD; grind

theorem isAP_tailHighFold {W1 W2 W3 : Nat → Rat} {r1 r2 r3 u1 u2 u3 : Rat}
    (hW : IsAP W1 W2 W3) (hr : r1 + r3 - 2 * r2 = 0) (hu : u1 + u3 - 2 * u2 = 0) :
    IsAP (tailHighFold r1 (seamYV r1 u1) W1) (tailHighFold r2 (seamYV r2 u2) W2)
      (tailHighFold r3 (seamYV r3 u3) W3) := by
  intro i; obtain ⟨k, hk⟩ := hW (i + 2); refine ⟨-2 * k, ?_⟩; unfold tailHighFold seamYV seamC; push_cast; grind

theorem modHalfSum_LLH {W1 W2 W3 : Nat → Rat} {z1 z2 z3 : Rat} (m : Nat)
    (hW : IsAP W1 W2 W3) (hz : z1 + z3 + z2 = 0) :
    ModHalfSum (tailL z1 (shift1 W1)) (tailL z3 (shift1 W3)) (tailH z2 (shift1 W2)) m := by
  intro i _; obtain ⟨k, hk⟩ := hW (i + 1); refine ⟨k, ?_⟩; unfold tailL tailH shift1; grind

theorem beta_succ (i : Nat) : beta (i + 1) = beta i * kap := by
  unfold beta; rw [Rat.pow_succ]; grind

theorem modHalfSum_seam_angular {W1 W2 W3 : Nat → Rat} {r1 r2 r3 u1 u2 u3 : Rat} (m : Nat)
    (hW : IsAP W1 W2 W3) (hr : r1 + r3 - 2 * r2 = 0) (hu : u1 + u3 - 2 * u2 = -1) :
    ModHalfSum (tailLowFold r1 (seamXD r1 u1) W1) (tailLowFold r3 (seamXD r3 u3) W3)
      (tailHighFold r2 (seamYV r2 u2) W2) m := by
  intro i _
  obtain ⟨k, hk⟩ := hW (i + 2)
  refine ⟨k, ?_⟩
  unfold tailLowFold tailHighFold seamXD seamYV seamC
  rw [beta_succ i]
  unfold kap x0 c0 b_c
  grind

theorem sameSidePStar_of_returnOk {z1 z2 z3 : Rat}
    (hc : Close3 z1 z2 z3 (10 / (J0 : Rat)))
    (h1 : z1 < p_star - eta ∨ p_star + eta < z1)
    (h2 : z2 < p_star - eta ∨ p_star + eta < z2)
    (h3 : z3 < p_star - eta ∨ p_star + eta < z3) :
    SameSidePStar z1 z2 z3 := by
  have hJ := invJ0_lt_eta
  unfold SameSidePStar
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · left; exact ⟨by unfold eta at *; grind, by unfold eta at *; grind, by unfold eta at *; grind⟩
  · exfalso; unfold Close3 at hc; grind
  · exfalso; unfold Close3 at hc; grind
  · exfalso; unfold Close3 at hc; grind
  · exfalso; unfold Close3 at hc; grind
  · exfalso; unfold Close3 at hc; grind
  · exfalso; unfold Close3 at hc; grind
  · right; exact ⟨by unfold eta at *; grind, by unfold eta at *; grind, by unfold eta at *; grind⟩

/-- Helper: signed obstruction when 1 and 2 are runBlock (n+2) and 3 is a forced stepOrd. -/
theorem signed_obstruction_twoRun_oneStep {n : Nat}
    {p1 p2 p3 m3 c3 : Rat} {W1 W2 W3 : Nat → Rat} {cr3 : Bool} {qs1 qs2 qs3 : List Rat}
    (hp1 : InStateI p1) (hp2 : InStateI p2)
    (hpsum : p1 + p2 + p3 ≤ 0)
    (hmg3 : g_c * p3 / 2 ≤ m3) (hcb3 : c3 ≤ 1 / 2 + b_c * p3 / 2)
    (hMge3 : -1 / 12 ≤ m3) (hMle3 : m3 ≤ 11 / 240) (hCle3 : c3 ≤ 3 / 4)
    (hW : ModHalfSum W1 W2 W3 (n + 2))
    (hr1 : runBlock (n + 2) p1 W1 = some qs1)
    (hr2 : runBlock (n + 2) p2 W2 = some qs2)
    (hs3 : stepOrd m3 c3 W3 cr3 (n + 1) (runBlock (n + 1)) = some qs3) : False := by
  obtain ⟨m1, c1, q1, hmg1, hcb1, hl1, hu1, ⟨k1, hk1⟩, hcont1⟩ :=
    signed_extract_step (by omega) hp1 hr1
  obtain ⟨m2, c2, q2, hmg2, hcb2, hl2, hu2, ⟨k2, hk2⟩, hcont2⟩ :=
    signed_extract_step (by omega) hp2 hr2
  unfold stepOrd at hs3; dsimp only at hs3
  let q3 := liftFrom m3 (W3 0)
  have h3_ext : m3 < q3 ∧ q3 < c3 ∧ (∃ k : Int, q3 = W3 0 + (k : Rat)) ∧
      (q3 < m3 + 1 / 2 → ∃ tl, runBlock (n + 1) (ZL q3) (tailL (ZL q3) (shift1 W3)) = some tl ∧ InStateI (ZL q3)) := by
    split at hs3
    · rename_i hcond
      split at hs3
      · cases hrec : runBlock (n + 1) (ZL q3) (tailL (ZL q3) (shift1 W3)) with
        | none => rw [hrec] at hs3; simp at hs3
        | some tl =>
          have hc := of_decide_eq_true hcond
          have hmr := rat_min_le_right (m3 + 1 / 2) c3
          obtain ⟨_, hz⟩ := ord_L_range hMge3 hMle3 hCle3 hc
          exact ⟨by unfold eta at hc; grind, by unfold eta at hc; grind,
            liftFrom_mod_int m3 (W3 0), fun _ => ⟨tl, rfl, hz⟩⟩
      · contradiction
    · split at hs3
      · rename_i _ hcond
        have hc := of_decide_eq_true hcond
        exact ⟨by unfold eta at hc; grind, by unfold eta at hc; grind,
          liftFrom_mod_int m3 (W3 0), fun hlt => by unfold eta at hc; grind⟩
      · contradiction
  obtain ⟨hl3, hu3, ⟨k3, hk3⟩, hcont3⟩ := h3_ext
  have hm : 0 ≤ m1 + m2 + m3 := by unfold g_c at hmg1 hmg2 hmg3; grind
  have hc : c1 + c2 + c3 ≤ 3 / 2 := by unfold b_c at hcb1 hcb2 hcb3; grind
  obtain ⟨k0, hk0⟩ := hW 0 (by omega)
  have hqsum : q1 + q2 + q3 = ((k0 + k1 + k2 + k3 : Int) : Rat) + 1 / 2 := by push_cast; grind
  obtain ⟨_, hlt1, hlt2, hlt3, hz0⟩ :=
    signed_step_forces_low hm hc hl1 hl2 hl3 hu1 hu2 hu3 hqsum
  obtain ⟨tl1, htl1, hz1⟩ := hcont1 hlt1
  obtain ⟨tl2, htl2, hz2⟩ := hcont2 hlt2
  obtain ⟨tl3, htl3, hz3⟩ := hcont3 hlt3
  exact signed_obstruction (n + 1) (by omega) (ZL q1) (ZL q2) (ZL q3)
    (tailL (ZL q1) (shift1 W1)) (tailL (ZL q2) (shift1 W2)) (tailL (ZL q3) (shift1 W3))
    tl1 tl2 tl3 hz1 hz2 hz3 (by grind) (modHalfSum_shiftL hW hz0) htl1 htl2 htl3

/-- 1. Negative carry in stepOrd is impossible. -/
theorem neg_carry_ord {M1 M2 M3 C1 C2 C3 : Rat} {W1 W2 W3 : Nat → Rat}
    {checkRet : Bool} {n' : Nat} {qs1 qs2 qs3 : List Rat}
    (hn : 1 ≤ n')
    (hMge1 : -1 / 12 ≤ M1) (hMle1 : M1 ≤ 11 / 240) (hCle1 : C1 ≤ 3 / 4)
    (hMge2 : -1 / 12 ≤ M2) (hCle2 : C2 ≤ 3 / 4)
    (hMge3 : -1 / 12 ≤ M3) (hMle3 : M3 ≤ 11 / 240) (hCle3 : C3 ≤ 3 / 4)
    (hM : Close3 M1 M2 M3 (6 / (J0 : Rat)))
    (hC2 : C2 ≤ M2 + 3 / 4)
    (hW : IsAP W1 W2 W3)
    (hr1 : stepOrd M1 C1 W1 checkRet n' (runBlock n') = some qs1)
    (hr2 : stepOrd M2 C2 W2 checkRet n' (runBlock n') = some qs2)
    (hr3 : stepOrd M3 C3 W3 checkRet n' (runBlock n') = some qs3)
    (hneg : liftFrom M1 (W1 0) + liftFrom M3 (W3 0) - 2 * liftFrom M2 (W2 0) = -1) :
    False := by
  have hJ := invJ0_lt_eta
  unfold stepOrd at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
  have hq1_lo : M1 + eta < liftFrom M1 (W1 0) := by
    split at hr1
    · rename_i hc; exact (of_decide_eq_true hc).1
    · split at hr1
      · rename_i _ hc; have := (of_decide_eq_true hc).1; grind
      · contradiction
  have hq3_lo : M3 + eta < liftFrom M3 (W3 0) := by
    split at hr3
    · rename_i hc; exact (of_decide_eq_true hc).1
    · split at hr3
      · rename_i _ hc; have := (of_decide_eq_true hc).1; grind
      · contradiction
  have hq2_hi : liftFrom M2 (W2 0) < C2 - eta := by
    split at hr2
    · rename_i hc; have := (of_decide_eq_true hc).2; have := rat_min_le_right (M2 + 1 / 2) C2; grind
    · split at hr2
      · rename_i _ hc; exact (of_decide_eq_true hc).2
      · contradiction
  have h1L : liftFrom M1 (W1 0) < M1 + 1 / 2 := by unfold Close3 at hM; grind
  have h3L : liftFrom M3 (W3 0) < M3 + 1 / 2 := by unfold Close3 at hM; grind
  have h2H : M2 + 1 / 2 < liftFrom M2 (W2 0) := by unfold Close3 at hM; grind
  split at hr1
  · rename_i hc1
    split at hr1
    · cases hrec1 : runBlock n' (ZL (liftFrom M1 (W1 0))) (tailL (ZL (liftFrom M1 (W1 0))) (shift1 W1)) with
      | none => rw [hrec1] at hr1; simp at hr1
      | some tl1 =>
        split at hr3
        · rename_i hc3
          split at hr3
          · cases hrec3 : runBlock n' (ZL (liftFrom M3 (W3 0))) (tailL (ZL (liftFrom M3 (W3 0))) (shift1 W3)) with
            | none => rw [hrec3] at hr3; simp at hr3
            | some tl3 =>
              split at hr2
              · rename_i hc2; exfalso
                have := (of_decide_eq_true hc2).2
                have := rat_min_le_left (M2 + 1 / 2) C2
                unfold eta at *; grind
              · split at hr2
                · rename_i _ hc2
                  split at hr2
                  · cases hrec2 : runBlock n' (ZH (liftFrom M2 (W2 0))) (tailH (ZH (liftFrom M2 (W2 0))) (shift1 W2)) with
                    | none => rw [hrec2] at hr2; simp at hr2
                    | some tl2 =>
                      obtain ⟨_, hz1⟩ := ord_L_range hMge1 hMle1 hCle1 (of_decide_eq_true hc1)
                      obtain ⟨_, hz3⟩ := ord_L_range hMge3 hMle3 hCle3 (of_decide_eq_true hc3)
                      obtain ⟨_, hz2⟩ := ord_H_range hMge2 hCle2 (of_decide_eq_true hc2)
                      have hz : ZL (liftFrom M1 (W1 0)) + ZL (liftFrom M3 (W3 0)) + ZH (liftFrom M2 (W2 0)) = 0 := by
                        unfold ZL ZH; grind
                      exact signed_obstruction n' hn _ _ _ _ _ _ tl1 tl3 tl2
                        hz1 hz3 hz2 (by grind) (modHalfSum_LLH n' hW hz) hrec1 hrec3 hrec2
                  · contradiction
                · contradiction
          · contradiction
        · split at hr3
          · rename_i _ hc3; exfalso; have := (of_decide_eq_true hc3).1; unfold eta at *; grind
          · contradiction
    · contradiction
  · split at hr1
    · rename_i _ hc1; exfalso; have := (of_decide_eq_true hc1).1; unfold eta at *; grind
    · contradiction

/-- Sheet parity helper: 2*(theta - thetaBase) is always an integer for u = liftFrom 0 (c - phi). -/
theorem sheet_double_int (r w : Rat) :
    let phi := -2 * w + 1 / 2 + beta1 * (2 / 3 - 4 * r)
    let u := liftFrom 0 (seamC r - phi)
    let theta := w + beta1 * (2 / 3 + 2 * r)
    let thetaBase := B_c - 2 * A_c - j_c + b_c * r + u / 2
    ∃ m : Int, 2 * (theta - thetaBase) = (m : Rat) := by
  intro phi u theta thetaBase
  obtain ⟨k, hk⟩ := liftFrom_sub_int 0 (seamC r - phi)
  refine ⟨-k, ?_⟩
  have hconst : -c0 + 1 / 2 + 2 * beta1 - 2 * (B_c - 2 * A_c - j_c) = 0 := by
    unfold c0 beta1 B_c A_c j_c; grind
  have hu : u = seamC r - phi + (k : Rat) := by grind
  change 2 * (w + beta1 * (2 / 3 + 2 * r) - (B_c - 2 * A_c - j_c + b_c * r + u / 2)) = ((-k : Int) : Rat)
  rw [hu]
  unfold seamC phi
  push_cast
  grind

theorem sheet_parity_eq {r1 r2 r3 w1 w2 w3 : Rat}
    (hr : r1 + r3 - 2 * r2 = 0)
    (hw : ∃ k : Int, w1 + w3 - 2 * w2 = (k : Rat))
    (hu : liftFrom 0 (seamC r1 - (-2 * w1 + 1 / 2 + beta1 * (2 / 3 - 4 * r1))) +
          liftFrom 0 (seamC r3 - (-2 * w3 + 1 / 2 + beta1 * (2 / 3 - 4 * r3))) -
          2 * liftFrom 0 (seamC r2 - (-2 * w2 + 1 / 2 + beta1 * (2 / 3 - 4 * r2))) = -1) :
    isSheetZero r1 w1 (liftFrom 0 (seamC r1 - (-2 * w1 + 1 / 2 + beta1 * (2 / 3 - 4 * r1)))) ≠
    isSheetZero r3 w3 (liftFrom 0 (seamC r3 - (-2 * w3 + 1 / 2 + beta1 * (2 / 3 - 4 * r3)))) := by
  let u1 := liftFrom 0 (seamC r1 - (-2 * w1 + 1 / 2 + beta1 * (2 / 3 - 4 * r1)))
  let u2 := liftFrom 0 (seamC r2 - (-2 * w2 + 1 / 2 + beta1 * (2 / 3 - 4 * r2)))
  let u3 := liftFrom 0 (seamC r3 - (-2 * w3 + 1 / 2 + beta1 * (2 / 3 - 4 * r3)))
  let d1s := (w1 + beta1 * (2 / 3 + 2 * r1)) - (B_c - 2 * A_c - j_c + b_c * r1 + u1 / 2)
  let d2s := (w2 + beta1 * (2 / 3 + 2 * r2)) - (B_c - 2 * A_c - j_c + b_c * r2 + u2 / 2)
  let d3s := (w3 + beta1 * (2 / 3 + 2 * r3)) - (B_c - 2 * A_c - j_c + b_c * r3 + u3 / 2)
  obtain ⟨m1, hm1⟩ := sheet_double_int r1 w1
  obtain ⟨m2, hm2⟩ := sheet_double_int r2 w2
  obtain ⟨m3, hm3⟩ := sheet_double_int r3 w3
  obtain ⟨kw, hkw⟩ := hw
  have hsum_int : m1 + m3 - 2 * m2 = 2 * kw + 1 := by
    have h1 : ((m1 + m3 - 2 * m2 : Int) : Rat) = ((2 * kw + 1 : Int) : Rat) := by
      push_cast; grind
    exact_mod_cast h1
  have hiff : ∀ (d : Rat) (m : Int), 2 * d = (m : Rat) → (decide (frac d = 0) = true ↔ m % 2 = 0) := by
    intro d m hm
    rw [decide_eq_true_eq]
    constructor
    · intro hfr
      have hd : d = (d.floor : Rat) := by unfold frac at hfr; grind
      have hm2 : (m : Rat) = ((2 * d.floor : Int) : Rat) := by push_cast; grind
      have hm2i : m = 2 * d.floor := by exact_mod_cast hm2
      omega
    · intro hev
      have hd : d = ((m / 2 : Int) : Rat) := by
        have hm2 : m = 2 * (m / 2) := by omega
        have hm2r : (m : Rat) = 2 * ((m / 2 : Int) : Rat) := by exact_mod_cast hm2
        grind
      rw [hd]
      have h0 : ((m / 2 : Int) : Rat) = 0 + ((m / 2 : Int) : Rat) := by grind
      rw [h0, frac_add_int]; unfold frac; rw [show (0 : Rat).floor = 0 from rfl]; grind
  intro heq
  unfold isSheetZero at heq; dsimp only at heq
  have h1 := hiff d1s m1 hm1
  have h3 := hiff d3s m3 hm3
  cases hb : decide (frac d1s = 0)
  · rw [hb] at heq h1
    have hb3 : decide (frac d3s = 0) = false := heq.symm
    rw [hb3] at h3
    have hm1o : m1 % 2 ≠ 0 := by intro h; exact Bool.false_ne_true (h1.mpr h)
    have hm3o : m3 % 2 ≠ 0 := by intro h; exact Bool.false_ne_true (h3.mpr h)
    omega
  · rw [hb] at heq h1
    have hb3 : decide (frac d3s = 0) = true := heq.symm
    rw [hb3] at h3
    have hm1e : m1 % 2 = 0 := h1.mp rfl
    have hm3e : m3 % 2 = 0 := h3.mp rfl
    omega

/-- 2. Negative angular carry in the seam (u1 + u3 - 2*u2 = -1) is impossible. -/
theorem neg_carry_angular {n : Nat} {q1 q2 q3 : Rat} {W1 W2 W3 : Nat → Rat}
    {tl1 tl2 tl3 : List Rat}
    (hq1 : 486 / 1000 + eta < q1 ∧ q1 < 522 / 1000 - eta)
    (hq2 : 486 / 1000 + eta < q2 ∧ q2 < 522 / 1000 - eta)
    (hq3 : 486 / 1000 + eta < q3 ∧ q3 < 522 / 1000 - eta)
    (hr : (q1 - 1 / 2) + (q3 - 1 / 2) - 2 * (q2 - 1 / 2) = 0)
    (hW : IsAP W1 W2 W3)
    (hu1 : eta < liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) ∧
           liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) < seamL (q1 - 1 / 2) - eta)
    (hu3 : eta < liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) ∧
           liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) < seamL (q3 - 1 / 2) - eta)
    (hu2 : seamL (q2 - 1 / 2) + eta < liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) ∧
           liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) < seamU (q2 - 1 / 2) - eta)
    (hneg : liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) +
            liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) -
            2 * liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) = -1)
    (hst1 : stepOrd
      (max (m_floor (seamX0 (q1 - 1 / 2) (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))))))
           (m_floor (seamX1 (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2))))))))
      (if isSheetZero (q1 - 1 / 2) (W1 1) (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))))
       then C_cap (seamX0 (q1 - 1 / 2) (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2))))))
       else C_cap (seamX1 (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))))))
      (tailLowFold (q1 - 1 / 2) (seamXD (q1 - 1 / 2) (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))))) W1)
      true (n + 1) (runBlock (n + 1)) = some tl1)
    (hst3 : stepOrd
      (max (m_floor (seamX0 (q3 - 1 / 2) (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))))))
           (m_floor (seamX1 (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2))))))))
      (if isSheetZero (q3 - 1 / 2) (W3 1) (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))))
       then C_cap (seamX0 (q3 - 1 / 2) (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2))))))
       else C_cap (seamX1 (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))))))
      (tailLowFold (q3 - 1 / 2) (seamXD (q3 - 1 / 2) (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))))) W3)
      true (n + 1) (runBlock (n + 1)) = some tl3)
    (hst2 : stepOrd
      (m_floor (seamY (q2 - 1 / 2) (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))))))
      (C_cap (seamY (q2 - 1 / 2) (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))))))
      (tailHighFold (q2 - 1 / 2) (seamYV (q2 - 1 / 2) (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))))) W2)
      true (n + 1) (runBlock (n + 1)) = some tl2) :
    False := by
  let r1 := q1 - 1 / 2
  let r2 := q2 - 1 / 2
  let r3 := q3 - 1 / 2
  let u1 := liftFrom 0 (seamC r1 - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r1)))
  let u2 := liftFrom 0 (seamC r2 - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r2)))
  let u3 := liftFrom 0 (seamC r3 - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r3)))
  obtain ⟨_, _, hM1ge, hM1le⟩ := seam_low_range hq1 hu1
  obtain ⟨_, _, hM3ge, hM3le⟩ := seam_low_range hq3 hu3
  obtain ⟨_, _, hYI2⟩ := seam_high_range hq2 hu2
  have hpar := sheet_parity_eq hr (hW 1) hneg
  have hhalf := modHalfSum_seam_angular (n + 2) hW hr hneg
  have hX0_le : ∀ r u, seamX0 r u ≤ a_c + 2 * u := fun r u => rat_min_le_left _ _
  have hY_le : seamY r2 u2 ≤ -a_c - ap_c - 2 * (2 * u2 - 1) := rat_min_le_left _ _
  cases hs1 : isSheetZero r1 (W1 1) u1
  · cases hs3 : isSheetZero r3 (W3 1) u3
    · exact hpar (by rw [hs1, hs3])
    · rw [hs1] at hst1; rw [hs3] at hst3; simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hst3
      have hsum : seamX1 u1 + seamX0 r3 u3 + seamY r2 u2 ≤ 0 := by
        have h1 := hX0_le r3 u3; unfold seamX1 at *; grind
      exact signed_obstruction_stepOrd (by omega) hsum
        (Rat.le_trans (m_floor_ge_gp _) (rat_le_max_right _ _))
        (Rat.le_trans (m_floor_ge_gp _) (rat_le_max_left _ _))
        (m_floor_ge_gp _)
        (C_cap_le_bp _) (C_cap_le_bp _) (C_cap_le_bp _)
        hM1ge hM1le (C_cap_le _) hM3ge hM3le (C_cap_le _)
        (m_floor_ge hYI2) (m_floor_le hYI2) (C_cap_le _)
        hhalf hst1 hst3 hst2
  · cases hs3 : isSheetZero r3 (W3 1) u3
    · rw [hs1] at hst1; rw [hs3] at hst3; simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hst3
      have hsum : seamX0 r1 u1 + seamX1 u3 + seamY r2 u2 ≤ 0 := by
        have h1 := hX0_le r1 u1; unfold seamX1 at *; grind
      exact signed_obstruction_stepOrd (by omega) hsum
        (Rat.le_trans (m_floor_ge_gp _) (rat_le_max_left _ _))
        (Rat.le_trans (m_floor_ge_gp _) (rat_le_max_right _ _))
        (m_floor_ge_gp _)
        (C_cap_le_bp _) (C_cap_le_bp _) (C_cap_le_bp _)
        hM1ge hM1le (C_cap_le _) hM3ge hM3le (C_cap_le _)
        (m_floor_ge hYI2) (m_floor_le hYI2) (C_cap_le _)
        hhalf hst1 hst3 hst2
    · exact hpar (by rw [hs1, hs3])

/-- Helper: when p < 0 and p ∈ I, runBlock (n+3) p W must take the L branch of stepOrd. -/
theorem runBlock_neg_state_is_L {n : Nat} {p : Rat} {W : Nat → Rat} {qs : List Rat}
    (hpI : InStateI p) (hp0 : p < 0)
    (hrun : runBlock (n + 3) p W = some qs) :
    let q := liftFrom (m_floor p) (W 0)
    (m_floor p + eta < q ∧ q < C_cap p - eta) ∧ InStateI (ZL q) ∧
    ∃ tl, runBlock (n + 2) (ZL q) (tailL (ZL q) (shift1 W)) = some tl := by
  have hp_star : p < p_star := by unfold p_star; grind
  have hCL : C_cap p ≤ m_floor p + 1 / 2 := by
    unfold C_cap m_floor b_c g_c
    have h1 := rat_min_le_left (1 / 2 + 19 / 16 * p / 2) (3 / 4)
    have h2 := rat_le_max_left (-1 / 6 * p / 2) (min (19 / 16 * p / 2 - 1 / 4) 0)
    grind
  have hstep_ex : ∃ cr, stepOrd (m_floor p) (C_cap p) W cr (n + 2) (runBlock (n + 2)) = some qs := by
    cases n with
    | zero => exact ⟨false, hrun⟩
    | succ m =>
      unfold runBlock at hrun; dsimp only at hrun
      rw [decide_eq_true hp_star] at hrun; simp only [↓reduceIte] at hrun
      exact ⟨true, hrun⟩
  obtain ⟨cr, hstep⟩ := hstep_ex
  unfold stepOrd at hstep; dsimp only at hstep
  split at hstep
  · rename_i hc
    split at hstep
    · cases hrec : runBlock (n + 2) (ZL (liftFrom (m_floor p) (W 0)))
          (tailL (ZL (liftFrom (m_floor p) (W 0))) (shift1 W)) with
      | none => rw [hrec] at hstep; simp at hstep
      | some tl =>
        have hc' := of_decide_eq_true hc
        have hmr := rat_min_le_right (m_floor p + 1 / 2) (C_cap p)
        obtain ⟨_, hz⟩ := ord_L_range (m_floor_ge hpI) (m_floor_le hpI) (C_cap_le p) hc'
        exact ⟨⟨hc'.1, by grind⟩, hz, tl, hrec⟩
    · contradiction
  · split at hstep
    · rename_i _ hc
      exfalso; have hc' := of_decide_eq_true hc; unfold eta at *; grind
    · simp at hstep

/-- 3. Seam middle (q1, q3 ∈ Direct L, q2 ∈ Seam, q1 + q3 - 2*q2 = -1) is impossible. -/
theorem neg_carry_seam_mid {n : Nat} {W1 W2 W3 : Nat → Rat} {tl1 tl2 tl3 : List Rat}
    (hW : IsAP W1 W2 W3)
    (hq1 : -d1 + eta < liftFrom (-d1) (W1 0) ∧ liftFrom (-d1) (W1 0) < 486 / 1000 - eta)
    (hq3 : -d1 + eta < liftFrom (-d1) (W3 0) ∧ liftFrom (-d1) (W3 0) < 486 / 1000 - eta)
    (hq2 : 486 / 1000 + eta < liftFrom (-d1) (W2 0) ∧ liftFrom (-d1) (W2 0) < 522 / 1000 - eta)
    (hneg : liftFrom (-d1) (W1 0) + liftFrom (-d1) (W3 0) - 2 * liftFrom (-d1) (W2 0) = -1)
    (hr1 : runBlock (n + 3) (ZL (liftFrom (-d1) (W1 0))) (tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W1)) = some tl1)
    (hr3 : runBlock (n + 3) (ZL (liftFrom (-d1) (W3 0))) (tailL (ZL (liftFrom (-d1) (W3 0))) (shift1 W3)) = some tl3)
    (hseam2 :
      let r := liftFrom (-d1) (W2 0) - 1 / 2
      let L := seamL r
      let U := seamU r
      let c := seamC r
      let w_in := W2 1
      let phi := -2 * w_in + 1 / 2 + beta1 * (2 / 3 - 4 * r)
      let u := liftFrom 0 (c - phi)
      let sh0 := isSheetZero r w_in u
      (if decide (eta < u ∧ u < L - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if sh0 then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W2) true (n + 1) (runBlock (n + 1))).map (fun tl => liftFrom (-d1) (W2 0) :: u :: tl)
      else if decide (L + eta < u ∧ u < U - eta) then
        if (if sh0 then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W2) true (n + 1) (runBlock (n + 1))).map (fun tl => liftFrom (-d1) (W2 0) :: u :: tl)
        else none
      else none) = some tl2) :
    False := by
  let s1 := liftFrom (-d1) (W1 0)
  let s3 := liftFrom (-d1) (W3 0)
  let r := liftFrom (-d1) (W2 0) - 1 / 2
  have hsr : s1 + s3 = 2 * r := by dsimp only [s1, s3, r]; grind
  have hs1_hi : s1 < 58 / 1000 := by dsimp only [s1]; unfold d1 eta at *; grind
  have hs3_hi : s3 < 58 / 1000 := by dsimp only [s3]; unfold d1 eta at *; grind
  have hz1_neg : ZL s1 < 0 := by unfold ZL; grind
  have hz3_neg : ZL s3 < 0 := by unfold ZL; grind
  obtain ⟨_, hz1I⟩ := directL_range hq1
  obtain ⟨_, hz3I⟩ := directL_range hq3
  obtain ⟨ht1_b, hzt1I, tl1', hrec1⟩ := runBlock_neg_state_is_L hz1I hz1_neg hr1
  obtain ⟨ht3_b, hzt3I, tl3', hrec3⟩ := runBlock_neg_state_is_L hz3I hz3_neg hr3
  let t1 := liftFrom (m_floor (ZL s1)) (tailL (ZL s1) (shift1 W1) 0)
  let t3 := liftFrom (m_floor (ZL s3)) (tailL (ZL s3) (shift1 W3) 0)
  let phi := -2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)
  let u := liftFrom 0 (seamC r - phi)
  have ht1_lo : 1 / 36 - 1 / 6 * s1 < t1 := by
    have hm := m_floor_ge_gp (ZL s1); dsimp only [t1] at *; unfold ZL g_c eta at *; grind
  have ht1_hi : t1 < 29 / 96 + 19 / 16 * s1 := by
    have hc := C_cap_le_bp (ZL s1); dsimp only [t1] at *; unfold ZL b_c eta at *; grind
  have ht3_lo : 1 / 36 - 1 / 6 * s3 < t3 := by
    have hm := m_floor_ge_gp (ZL s3); dsimp only [t3] at *; unfold ZL g_c eta at *; grind
  have ht3_hi : t3 < 29 / 96 + 19 / 16 * s3 := by
    have hc := C_cap_le_bp (ZL s3); dsimp only [t3] at *; unfold ZL b_c eta at *; grind
  have hu_mod : ∃ m : Int, u - (seamC r - 1 / 2 + t1 + t3) = (m : Rat) := by
    obtain ⟨k1, hk1⟩ := liftFrom_sub_int (m_floor (ZL s1)) (tailL (ZL s1) (shift1 W1) 0)
    obtain ⟨k3, hk3⟩ := liftFrom_sub_int (m_floor (ZL s3)) (tailL (ZL s3) (shift1 W3) 0)
    obtain ⟨ku, hku⟩ := liftFrom_sub_int 0 (seamC r - phi)
    obtain ⟨kw, hkw⟩ := hW 1
    refine ⟨ku - k1 - k3 - kw, ?_⟩
    have hb0 : beta 0 = beta1 := by unfold beta; simp
    have hk1' : t1 - (W1 1 + beta 0 * (2 * s1 - 1 / 3)) = (k1 : Rat) := hk1
    have hk3' : t3 - (W3 1 + beta 0 * (2 * s3 - 1 / 3)) = (k3 : Rat) := hk3
    have hku' : u - (seamC r - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r))) = (ku : Rat) := hku
    rw [hb0] at hk1' hk3'
    push_cast; grind
  have hval_lo : seamL r < seamC r - 1 / 2 + t1 + t3 := by
    unfold seamL seamC L0 c0 b_c g_c; grind
  have hval_hi : seamC r - 1 / 2 + t1 + t3 < 1 := by
    unfold seamC c0 b_c; grind
  have hu_eq : u = seamC r - 1 / 2 + t1 + t3 := by
    obtain ⟨m, hm⟩ := hu_mod
    have hu0 : 0 ≤ u := liftFrom_ge 0 _
    have hu1 : u < 1 := by have := liftFrom_lt 0 (seamC r - phi); grind
    have hL0 : 0 < seamL r := by dsimp only [r]; unfold seamL L0 b_c g_c eta at *; grind
    have hmi_lo : (-1 : Int) < m := int_lt_of_rat_lt (by simpa using (by grind : (-1 : Rat) < (m : Rat)))
    have hmi_hi : m < (1 : Int) := int_lt_of_rat_lt (by simpa using (by grind : (m : Rat) < (1 : Rat)))
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm; grind
  dsimp only at hseam2
  have hnotlow : ¬ (eta < u ∧ u < seamL r - eta) := by unfold eta; grind
  rw [decide_eq_false hnotlow] at hseam2; simp only [Bool.false_eq_true, ↓reduceIte] at hseam2
  split at hseam2
  · rename_i huH
    have hst2_ex : ∃ tl2', stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
        (tailHighFold r (seamYV r u) W2) true (n + 1) (runBlock (n + 1)) = some tl2' := by
      cases hst2 : stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
          (tailHighFold r (seamYV r u) W2) true (n + 1) (runBlock (n + 1)) with
      | none => rw [hst2] at hseam2; simp at hseam2
      | some tl2' => exact ⟨tl2', rfl⟩
    obtain ⟨tl2', hst2⟩ := hst2_ex
    obtain ⟨_, _, hYI⟩ := seam_high_range hq2 (of_decide_eq_true huH)
    have hY_sum : ZL t1 + ZL t3 + seamY r u ≤ 0 := by
      have hYle : seamY r u ≤ seamYV r u := rat_min_le_right _ _
      unfold ZL; unfold seamYV at hYle; grind
    have hhalf : ModHalfSum (tailL (ZL t1) (shift1 (tailL (ZL s1) (shift1 W1))))
        (tailL (ZL t3) (shift1 (tailL (ZL s3) (shift1 W3))))
        (tailHighFold r (seamYV r u) W2) (n + 2) := by
      intro i _
      obtain ⟨k, hk⟩ := hW (i + 2)
      refine ⟨k, ?_⟩
      unfold tailL shift1 tailHighFold ZL seamYV
      grind
    exact signed_obstruction_twoRun_oneStep hzt1I hzt3I hY_sum
      (m_floor_ge_gp _) (C_cap_le_bp _)
      (m_floor_ge hYI) (m_floor_le hYI) (C_cap_le _)
      hhalf hrec1 hrec3 hst2
  · simp at hseam2

/-- 4. Seam endpoint (q1 ∈ Direct L, q3 ∈ Seam, q2 ∈ Restricted, q1 + q3 - 2*q2 = -1) is impossible. -/
theorem neg_carry_seam_end {n : Nat} {W1 W2 W3 : Nat → Rat} {tl1 tl2 tl3 : List Rat}
    (hW : IsAP W1 W2 W3)
    (hq1 : -d1 + eta < liftFrom (-d1) (W1 0) ∧ liftFrom (-d1) (W1 0) < 486 / 1000 - eta)
    (hq3 : 486 / 1000 + eta < liftFrom (-d1) (W3 0) ∧ liftFrom (-d1) (W3 0) < 522 / 1000 - eta)
    (hq2 : 736 / 1000 + eta < liftFrom (-d1) (W2 0) ∧ liftFrom (-d1) (W2 0) < 754 / 1000 - eta)
    (hneg : liftFrom (-d1) (W1 0) + liftFrom (-d1) (W3 0) - 2 * liftFrom (-d1) (W2 0) = -1)
    (hr1 : runBlock (n + 3) (ZL (liftFrom (-d1) (W1 0))) (tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W1)) = some tl1)
    (ht2_b : j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4) + eta <
             liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0) ∧
             liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0) <
             H_c - 2 * b_c * (liftFrom (-d1) (W2 0) - 3 / 4) - eta)
    (hr2 : runBlock (n + 2)
             (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0)))
             (tailL (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0)))
               (shift1 (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2)))) = some tl2)
    (hseam3 :
      let r := liftFrom (-d1) (W3 0) - 1 / 2
      let L := seamL r
      let U := seamU r
      let c := seamC r
      let w_in := W3 1
      let phi := -2 * w_in + 1 / 2 + beta1 * (2 / 3 - 4 * r)
      let u := liftFrom 0 (c - phi)
      let sh0 := isSheetZero r w_in u
      (if decide (eta < u ∧ u < L - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if sh0 then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W3) true (n + 1) (runBlock (n + 1))).map (fun tl => liftFrom (-d1) (W3 0) :: u :: tl)
      else if decide (L + eta < u ∧ u < U - eta) then
        if (if sh0 then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W3) true (n + 1) (runBlock (n + 1))).map (fun tl => liftFrom (-d1) (W3 0) :: u :: tl)
        else none
      else none) = some tl3) :
    False := by
  let s := liftFrom (-d1) (W1 0)
  let r := liftFrom (-d1) (W3 0) - 1 / 2
  let h := liftFrom (-d1) (W2 0) - 3 / 4
  have hsrh : s + r = 2 * h := by dsimp only [s, r, h]; grind
  have hs_hi : s < 22 / 1000 := by dsimp only [s]; unfold d1 eta at *; grind
  have hzs_neg : ZL s < 0 := by unfold ZL; grind
  obtain ⟨_, hzsI⟩ := directL_range hq1
  obtain ⟨_, _, hz2I⟩ := restricted_range hq2 ht2_b
  obtain ⟨hts_b, hztsI, tl1', hrec1⟩ := runBlock_neg_state_is_L hzsI hzs_neg hr1
  let ts := liftFrom (m_floor (ZL s)) (tailL (ZL s) (shift1 W1) 0)
  let th := liftFrom (j_c - 2 * g_c * h) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0)
  let phi := -2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)
  let u := liftFrom 0 (seamC r - phi)
  let theta := W3 1 + beta1 * (2 / 3 + 2 * r)
  let theta0 := B_c - 2 * A_c - j_c + b_c * r + u / 2
  let D0 := 1 / 2 - ts - th
  have hts_lo : 1 / 36 - 1 / 6 * s < ts := by
    have hm := m_floor_ge_gp (ZL s); dsimp only [ts] at *; unfold ZL g_c eta at *; grind
  have hts_hi : ts < 29 / 96 + 19 / 16 * s := by
    have hc := C_cap_le_bp (ZL s); dsimp only [ts] at *; unfold ZL b_c eta at *; grind
  have hD0_lo : 1 / 2 - B_c - H_c + b_c * r < D0 := by
    dsimp only [D0, th, h] at *; unfold B_c H_c b_c eta at *; grind
  have hD0_hi : D0 < 1 / 2 - A_c - j_c + g_c * r := by
    dsimp only [D0, th, h] at *; unfold A_c j_c g_c eta at *; grind
  have hth_D0 : ∃ m : Int, theta - D0 = (m : Rat) := by
    obtain ⟨ks, hks⟩ := liftFrom_sub_int (m_floor (ZL s)) (tailL (ZL s) (shift1 W1) 0)
    obtain ⟨kh, hkh⟩ := liftFrom_sub_int (j_c - 2 * g_c * h) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0)
    obtain ⟨kw, hkw⟩ := hW 1
    refine ⟨kw + ks + kh, ?_⟩
    have hb0 : beta 0 = beta1 := by unfold beta; simp
    have hks' : ts - (W1 1 + beta 0 * (2 * s - 1 / 3)) = (ks : Rat) := hks
    have hkh' : th - (-2 * W2 1 + 1 / 2 + beta 0 * (8 / 3 - 4 * (h + 3 / 4))) = (kh : Rat) := by
      have hheq : liftFrom (-d1) (W2 0) = h + 3 / 4 := by dsimp only [h]; grind
      change th - (-2 * W2 1 + 1 / 2 + beta 0 * (8 / 3 - 4 * liftFrom (-d1) (W2 0))) = (kh : Rat) at hkh
      rw [hheq] at hkh; exact hkh
    rw [hb0] at hks' hkh'
    dsimp only [theta, D0]
    push_cast; grind
  have hu0 : 0 ≤ u := liftFrom_ge 0 _
  have hu1 : u < 1 := by have := liftFrom_lt 0 (seamC r - phi); grind
  have hth0_lo : 13 / 100 < theta0 := by
    dsimp only [theta0, r]; unfold B_c A_c j_c b_c eta at *; grind
  have hth0_hi : theta0 < 78 / 100 := by
    dsimp only [theta0, r]; unfold B_c A_c j_c b_c eta at *; grind
  have hD0_num_lo : -2 / 100 < D0 := by
    dsimp only [r] at hD0_lo; unfold B_c H_c b_c eta at *; grind
  have hD0_num_hi : D0 < 40 / 100 := by
    dsimp only [r] at hD0_hi; unfold A_c j_c g_c eta at *; grind
  obtain ⟨m2, hm2⟩ := sheet_double_int r (W3 1)
  cases hsh : isSheetZero r (W3 1) u
  · have hfr_ne : frac (theta - theta0) ≠ 0 := by
      unfold isSheetZero at hsh; dsimp only at hsh; exact of_decide_eq_false hsh
    have hm2_odd : m2 % 2 ≠ 0 := by
      intro hev
      have hd : theta - theta0 = ((m2 / 2 : Int) : Rat) := by
        have hm' : m2 = 2 * (m2 / 2) := by omega
        have hmr : (m2 : Rat) = 2 * ((m2 / 2 : Int) : Rat) := by exact_mod_cast hm'
        grind
      apply hfr_ne
      rw [hd]
      have h0 : ((m2 / 2 : Int) : Rat) = 0 + ((m2 / 2 : Int) : Rat) := by grind
      rw [h0, frac_add_int]; unfold frac; rw [show (0 : Rat).floor = 0 from rfl]; grind
    have hu_lt_U : u < seamU r := by
      dsimp only at hseam3
      split at hseam3
      · rename_i hc; have := (of_decide_eq_true hc).2; unfold seamU seamL L0 b_c g_c eta at *; grind
      · split at hseam3
        · rename_i _ hc; have := (of_decide_eq_true hc).2; unfold eta at *; grind
        · contradiction
    have hth0_hi' : theta0 < 57 / 100 := by
      dsimp only [theta0, r] at *; unfold seamU seamL L0 B_c A_c j_c b_c g_c eta at *; grind
    obtain ⟨md, hmd⟩ := hth_D0
    have hdiff : 2 * (D0 - theta0) = ((m2 - 2 * md : Int) : Rat) := by push_cast; grind
    have hlo2i : (-2 : Int) < m2 - 2 * md :=
      int_lt_of_rat_lt (by simpa using (by grind : (-2 : Rat) < ((m2 - 2 * md : Int) : Rat)))
    have hhi2i : m2 - 2 * md < (1 : Int) :=
      int_lt_of_rat_lt (by simpa using (by grind : ((m2 - 2 * md : Int) : Rat) < (1 : Rat)))
    have hm_eq : m2 - 2 * md = -1 := by omega
    have hD0_eq : D0 = theta0 - 1 / 2 := by rw [hm_eq] at hdiff; simp at hdiff; grind
    have hu_gt_P : P_star < u := by dsimp only [theta0] at hD0_eq; unfold P_star B_c A_c j_c H_c b_c at *; grind
    dsimp only at hseam3
    have hnotL : ¬ (eta < u ∧ u < seamL r - eta) := by
      unfold seamL L0 P_star b_c g_c eta at *; grind
    rw [decide_eq_false hnotL] at hseam3; simp only [Bool.false_eq_true, ↓reduceIte] at hseam3
    split at hseam3
    · rw [hsh] at hseam3; simp only [Bool.false_eq_true, ↓reduceIte] at hseam3
      have hnotP : ¬ (u < P_star - eta) := by unfold eta; grind
      rw [decide_eq_false hnotP] at hseam3; simp at hseam3
    · simp at hseam3
  · have hfr0 : frac (theta - theta0) = 0 := by
      unfold isSheetZero at hsh; dsimp only at hsh; exact of_decide_eq_true hsh
    have hth_int : theta - theta0 = ((theta - theta0).floor : Rat) := by unfold frac at hfr0; grind
    obtain ⟨md, hmd⟩ := hth_D0
    have hdiff : D0 - theta0 = (((theta - theta0).floor - md : Int) : Rat) := by push_cast; grind
    have hlo1i : (-1 : Int) < (theta - theta0).floor - md :=
      int_lt_of_rat_lt (by simpa using (by grind : (-1 : Rat) < (((theta - theta0).floor - md : Int) : Rat)))
    have hhi1i : (theta - theta0).floor - md < (1 : Int) :=
      int_lt_of_rat_lt (by simpa using (by grind : (((theta - theta0).floor - md : Int) : Rat) < (1 : Rat)))
    have hm0 : (theta - theta0).floor - md = 0 := by omega
    have hD0_eq : D0 = theta0 := by rw [hm0] at hdiff; simp at hdiff; grind
    have hu_lt_L : u < seamL r := by dsimp only [theta0] at hD0_eq; unfold seamL L0 A_c B_c j_c b_c g_c at *; grind
    dsimp only at hseam3
    have hnotH : ¬ (seamL r + eta < u ∧ u < seamU r - eta) := by unfold eta; grind
    split at hseam3
    · rename_i huL

      cases hst3 : stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (C_cap (seamX0 r u)) (tailLowFold r (seamXD r u) W3) true (n + 1) (runBlock (n + 1)) with
      | none => rw [hst3] at hseam3; simp at hseam3
      | some tl3' =>
        obtain ⟨_, _, hM3ge, hM3le⟩ := seam_low_range hq3 (of_decide_eq_true huL)
        have hX_sum : ZL ts + ZL th + seamX0 r u ≤ 0 := by
          have hXle : seamX0 r u ≤ seamXD r u := rat_min_le_right _ _
          dsimp only [D0, theta0] at hD0_eq; unfold ZL; unfold seamXD x0 B_c A_c j_c b_c at *; grind
        have hhalf : ModHalfSum
            (tailL (ZL ts) (shift1 (tailL (ZL s) (shift1 W1))))
            (tailL (ZL th) (shift1 (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2))))
            (tailLowFold r (seamXD r u) W3) (n + 2) := by
          intro i _
          obtain ⟨k, hk⟩ := hW (i + 2)
          refine ⟨k, ?_⟩
          have hts_th : ts + th = 1 / 2 - (B_c - 2 * A_c - j_c + b_c * r + u / 2) := by
            dsimp only [D0, theta0] at hD0_eq; grind
          have hconst : 1 - 2 * (B_c - 2 * A_c - j_c) - 2 / 3 + x0 = 0 := by
            unfold B_c A_c j_c x0; grind
          have hs_q : s + (r + 1 / 2) - 2 * liftFrom (-d1) (W2 0) = -1 := by
            dsimp only [s, r]; grind
          change (W1 (i + 2) + beta (i + 1) * (2 * s - 1 / 3) + beta i * (2 * ts - 1 / 3)) +
            ((-2 * W2 (i + 2) + 1 / 2 + beta (i + 1) * (8 / 3 - 4 * liftFrom (-d1) (W2 0))) + beta i * (2 * th - 1 / 3)) +
            (W3 (i + 2) + beta (i + 1) * (2 / 3 + 2 * r) + beta i * (x0 + u + 2 * b_c * r)) = (k : Rat) + 1 / 2
          grind
        exact signed_obstruction_twoRun_oneStep hztsI hz2I hX_sum
          (Rat.le_trans (m_floor_ge_gp _) (rat_le_max_left _ _))
          (C_cap_le_bp _)
          hM3ge hM3le (C_cap_le _)
          hhalf hrec1 hr2 hst3
    · rw [decide_eq_false hnotH] at hseam3; simp at hseam3

/-- 5. Restricted D-R-D (q1, q3 ∈ Direct L, q2 ∈ Restricted, q1 + q3 - 2*q2 = -1) is impossible. -/
theorem neg_carry_restr_dd {n : Nat} {W1 W2 W3 : Nat → Rat} {tl1 tl2 tl3 : List Rat}
    (hW : IsAP W1 W2 W3)
    (hq1 : -d1 + eta < liftFrom (-d1) (W1 0) ∧ liftFrom (-d1) (W1 0) < 486 / 1000 - eta)
    (hq3 : -d1 + eta < liftFrom (-d1) (W3 0) ∧ liftFrom (-d1) (W3 0) < 486 / 1000 - eta)
    (hq2 : 736 / 1000 + eta < liftFrom (-d1) (W2 0) ∧ liftFrom (-d1) (W2 0) < 754 / 1000 - eta)
    (hneg : liftFrom (-d1) (W1 0) + liftFrom (-d1) (W3 0) - 2 * liftFrom (-d1) (W2 0) = -1)
    (hr1 : runBlock (n + 3) (ZL (liftFrom (-d1) (W1 0))) (tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W1)) = some tl1)
    (hr3 : runBlock (n + 3) (ZL (liftFrom (-d1) (W3 0))) (tailL (ZL (liftFrom (-d1) (W3 0))) (shift1 W3)) = some tl3)
    (ht2_b : j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4) + eta <
             liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0) ∧
             liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0) <
             H_c - 2 * b_c * (liftFrom (-d1) (W2 0) - 3 / 4) - eta)
    (hr2 : runBlock (n + 2)
             (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0)))
             (tailL (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W2 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2) 0)))
               (shift1 (tailH (ZH (liftFrom (-d1) (W2 0))) (shift1 W2)))) = some tl2) :
    False := by
  let p1 := ZL (liftFrom (-d1) (W1 0))
  let p3 := ZL (liftFrom (-d1) (W3 0))
  let p2 := ZH (liftFrom (-d1) (W2 0))
  let V1 := tailL p1 (shift1 W1)
  let V3 := tailL p3 (shift1 W3)
  let V2 := tailH p2 (shift1 W2)
  obtain ⟨_, hp1I⟩ := directL_range hq1
  obtain ⟨_, hp3I⟩ := directL_range hq3
  obtain ⟨_, _, hz2I⟩ := restricted_range hq2 ht2_b
  have hp_sum : p1 + p3 + p2 = 0 := by dsimp only [p1, p2, p3]; unfold ZL ZH; grind
  have hhalf : ModHalfSum V1 V3 V2 (n + 3) := modHalfSum_LLH (n + 3) hW hp_sum
  obtain ⟨m1, c1, q1, hmg1, hcb1, hl1, hu1, ⟨k1, hk1⟩, hcont1⟩ :=
    signed_extract_step (by omega) hp1I hr1
  obtain ⟨m3, c3, q3, hmg3, hcb3, hl3, hu3, ⟨k3, hk3⟩, hcont3⟩ :=
    signed_extract_step (by omega) hp3I hr3
  let h := liftFrom (-d1) (W2 0) - 3 / 4
  let m2 := j_c - 2 * g_c * h
  let c2 := H_c - 2 * b_c * h
  let q2 := liftFrom m2 (V2 0)
  have hmg2 : g_c * p2 / 2 ≤ m2 := by dsimp only [p2, m2, h]; unfold ZH j_c g_c; grind
  have hcb2 : c2 ≤ 1 / 2 + b_c * p2 / 2 := by dsimp only [p2, c2, h]; unfold ZH H_c b_c; grind
  have hm : 0 ≤ m1 + m3 + m2 := by unfold g_c at hmg1 hmg3 hmg2; grind
  have hc : c1 + c3 + c2 ≤ 3 / 2 := by unfold b_c at hcb1 hcb3 hcb2; grind
  obtain ⟨k0, hk0⟩ := hhalf 0 (by omega)
  obtain ⟨k2, hk2⟩ := liftFrom_mod_int m2 (V2 0)
  have hqsum : q1 + q3 + q2 = ((k0 + k1 + k3 + k2 : Int) : Rat) + 1 / 2 := by push_cast; grind
  obtain ⟨_, hlt1, hlt3, _, hz0⟩ :=
    signed_step_forces_low hm hc hl1 hl3 (by unfold eta at ht2_b; grind) hu1 hu3 (by unfold eta at ht2_b; grind) hqsum
  obtain ⟨tl1', htl1', hz1⟩ := hcont1 hlt1
  obtain ⟨tl3', htl3', hz3⟩ := hcont3 hlt3
  exact signed_obstruction (n + 2) (by omega) (ZL q1) (ZL q3) (ZL q2)
    (tailL (ZL q1) (shift1 V1)) (tailL (ZL q3) (shift1 V3)) (tailL (ZL q2) (shift1 V2))
    tl1' tl3' tl2 hz1 hz3 hz2I (by grind) (modHalfSum_shiftL hhalf hz0) htl1' htl3' hr2

end FoldPayNeg

#print axioms FoldPayNeg.neg_carry_ord
#print axioms FoldPayNeg.neg_carry_angular
#print axioms FoldPayNeg.neg_carry_seam_mid
#print axioms FoldPayNeg.neg_carry_seam_end
#print axioms FoldPayNeg.neg_carry_restr_dd
