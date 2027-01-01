module
public import FoldPay

@[expose] public section

/-! Pivot-block separation and multi-block payment theorem:
    family_pays : FoldAll.Pays N (familyF t N j) (familyH t j) 1. -/
namespace FoldPayPivot
open IntervalCut FoldRat FoldChart FoldPayScore FoldPayNeg FoldPay
open FoldScale (s B Q)

def ModIntEq (W1 W3 : Nat → Rat) (idx : Nat) : Prop :=
  ∀ k < idx, ∃ m : Int, W3 k - W1 k = (m : Rat)

def HasOddGap (d : Rat) (M : Nat) : Prop :=
  ∀ (a : Nat) (m : Int),
    (1 : Rat) / (M : Rat) ≤ (2 : Rat) ^ a * d - (m : Rat) ∨
    (1 : Rat) / (M : Rat) ≤ (m : Rat) - (2 : Rat) ^ a * d

theorem hasOddGap_mul_two {d : Rat} {M : Nat} (h : HasOddGap d M) : HasOddGap (2 * d) M := by
  intro a m
  have h1 := h (a + 1) m
  have hp : (2 : Rat) ^ (a + 1) * d = (2 : Rat) ^ a * (2 * d) := by rw [Rat.pow_succ]; grind
  rw [hp] at h1; exact h1

theorem hasOddGap_mul_neg_two {d : Rat} {M : Nat} (h : HasOddGap d M) : HasOddGap (-2 * d) M := by
  intro a m
  have h1 := h (a + 1) (-m)
  have hp : (2 : Rat) ^ (a + 1) * d = -((2 : Rat) ^ a * (-2 * d)) := by rw [Rat.pow_succ]; grind
  rw [hp] at h1
  push_cast at h1
  rcases h1 with h1 | h1
  · right; grind
  · left; grind

theorem two_div_Q2_le_two {M : Nat} (hM : 1 ≤ M) :
    (2 : Rat) / ((M : Rat) * (M : Rat)) ≤ 2 := by
  have h1 : (1 : Rat) ≤ (M : Rat) := by exact_mod_cast hM
  have h2 : (1 : Rat) ≤ (M : Rat) * (M : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ (1 : Rat))
    have := Rat.mul_le_mul_of_nonneg_right h1 (by grind : (0 : Rat) ≤ (M : Rat))
    grind
  have hpos : (0 : Rat) < (M : Rat) * (M : Rat) := by grind
  apply Classical.byContradiction; intro hn
  have hgt : (2 : Rat) < 2 / ((M : Rat) * (M : Rat)) := by grind
  have hm := Rat.mul_lt_mul_of_pos_right hgt hpos
  have hne : (M : Rat) * (M : Rat) ≠ 0 := by grind
  grind

theorem two_div_Q2_nonneg {M : Nat} (hM : 1 ≤ M) :
    (0 : Rat) ≤ (2 : Rat) / ((M : Rat) * (M : Rat)) := by
  have hMp : (0 : Rat) < (M : Rat) := by exact_mod_cast (by omega : 0 < M)
  have hpos : (0 : Rat) < (M : Rat) * (M : Rat) := Rat.mul_pos hMp hMp
  apply Classical.byContradiction; intro hn
  have hlt : (2 : Rat) / ((M : Rat) * (M : Rat)) < 0 := by grind
  have hm := Rat.mul_lt_mul_of_pos_right hlt hpos
  have hne : (M : Rat) * (M : Rat) ≠ 0 := by grind
  grind

theorem two_div_Q2_le_step {M : Nat} (hM : 1 ≤ M) :
    (2 : Rat) / ((M : Rat) * (M : Rat)) ≤
      ((2 * J0 ^ 2 : Nat) : Rat) * ((1 / (M : Rat)) * (1 / (M : Rat))) := by
  have h1 : (2 : Rat) ≤ ((2 * J0 ^ 2 : Nat) : Rat) := by
    have : 2 ≤ 2 * J0 ^ 2 := by unfold J0; decide
    exact_mod_cast this
  have hMp : (0 : Rat) < (M : Rat) := by exact_mod_cast (by omega : 0 < M)
  have hne : (M : Rat) ≠ 0 := by grind
  have hinv0 : (0 : Rat) ≤ 1 / (M : Rat) := by
    apply Classical.byContradiction; intro hn
    have hlt : 1 / (M : Rat) < 0 := by grind
    have hm := Rat.mul_lt_mul_of_pos_right hlt hMp
    grind
  have hsq0 : (0 : Rat) ≤ (1 / (M : Rat)) * (1 / (M : Rat)) := Rat.mul_nonneg hinv0 hinv0
  have heq : (2 : Rat) / ((M : Rat) * (M : Rat)) = 2 * ((1 / (M : Rat)) * (1 / (M : Rat))) := by
    have h1m : (M : Rat) * (1 / (M : Rat)) = 1 := by grind
    grind
  rw [heq]
  exact Rat.mul_le_mul_of_nonneg_right h1 hsq0

theorem invM_nonneg {M : Nat} (hM : 1 ≤ M) : (0 : Rat) ≤ 1 / (M : Rat) := by
  have hMp : (0 : Rat) < (M : Rat) := by exact_mod_cast (by omega : 0 < M)
  apply Classical.byContradiction; intro hn
  have hlt : 1 / (M : Rat) < 0 := by grind
  have hm := Rat.mul_lt_mul_of_pos_right hlt hMp
  have hne : (M : Rat) ≠ 0 := by grind
  grind

theorem liftFrom_eq_of_modInt {lo x1 x3 : Rat} (h : ∃ m : Int, x3 - x1 = (m : Rat)) :
    liftFrom lo x3 = liftFrom lo x1 := by
  obtain ⟨m, hm⟩ := h
  have hx : x3 = x1 + (m : Rat) := by grind
  rw [hx, liftFrom_add_int]

theorem isSheetZero_eq_of_modInt {r u w1 w3 : Rat} (h : ∃ m : Int, w3 - w1 = (m : Rat)) :
    isSheetZero r w3 u = isSheetZero r w1 u := by
  obtain ⟨m, hm⟩ := h
  have hw : w3 = w1 + (m : Rat) := by grind
  rw [hw, isSheetZero_add_int]

theorem liftFrom_gap {lo x1 x3 : Rat} {M : Nat} (h : HasOddGap (x3 - x1) M) :
    1 / (M : Rat) ≤ liftFrom lo x1 - liftFrom lo x3 ∨
    1 / (M : Rat) ≤ liftFrom lo x3 - liftFrom lo x1 := by
  obtain ⟨k1, hk1⟩ := liftFrom_sub_int lo x1
  obtain ⟨k3, hk3⟩ := liftFrom_sub_int lo x3
  have hg := h 0 (k1 - k3)
  have hp0 : (2 : Rat) ^ 0 = 1 := rfl
  rw [hp0] at hg
  push_cast at hg
  rcases hg with hg | hg
  · right; grind
  · left; grind

theorem modIntEq_tailL {W1 W3 : Nat → Rat} {z : Rat} {idx : Nat}
    (h : ModIntEq W1 W3 (idx + 1)) :
    ModIntEq (tailL z (shift1 W1)) (tailL z (shift1 W3)) idx := by
  intro k hk; obtain ⟨m, hm⟩ := h (k + 1) (by omega); exact ⟨m, by unfold tailL shift1; grind⟩

theorem modIntEq_tailH {W1 W3 : Nat → Rat} {z : Rat} {idx : Nat}
    (h : ModIntEq W1 W3 (idx + 1)) :
    ModIntEq (tailH z (shift1 W1)) (tailH z (shift1 W3)) idx := by
  intro k hk; obtain ⟨m, hm⟩ := h (k + 1) (by omega); exact ⟨-2 * m, by unfold tailH shift1; push_cast; grind⟩

theorem modIntEq_tailLowFold {W1 W3 : Nat → Rat} {r xD : Rat} {idx : Nat}
    (h : ModIntEq W1 W3 (idx + 2)) :
    ModIntEq (tailLowFold r xD W1) (tailLowFold r xD W3) idx := by
  intro k hk; obtain ⟨m, hm⟩ := h (k + 2) (by omega); exact ⟨m, by unfold tailLowFold; grind⟩

theorem modIntEq_tailHighFold {W1 W3 : Nat → Rat} {r yV : Rat} {idx : Nat}
    (h : ModIntEq W1 W3 (idx + 2)) :
    ModIntEq (tailHighFold r yV W1) (tailHighFold r yV W3) idx := by
  intro k hk; obtain ⟨m, hm⟩ := h (k + 2) (by omega); exact ⟨-2 * m, by unfold tailHighFold; push_cast; grind⟩

theorem stepOrd_head {M C : Rat} {W : Nat → Rat} {cr : Bool} {n' : Nat} {qs : List Rat}
    (hst : stepOrd M C W cr n' (runBlock n') = some qs) :
    ∃ tl, qs = liftFrom M (W 0) :: tl := by
  unfold stepOrd at hst; dsimp only at hst
  split at hst
  · split at hst
    · cases h : runBlock n' _ _ with
      | none => rw [h] at hst; simp at hst
      | some tl => rw [h] at hst; simp at hst; exact ⟨tl, hst.symm⟩
    · simp at hst
  · split at hst
    · split at hst
      · cases h : runBlock n' _ _ with
        | none => rw [h] at hst; simp at hst
        | some tl => rw [h] at hst; simp at hst; exact ⟨tl, hst.symm⟩
      · simp at hst
    · simp at hst

theorem enlarged_head {m : Nat} {p : Rat} {W : Nat → Rat} {qs : List Rat}
    (hp : p_star ≤ p) (hr : runBlock (m + 4) p W = some qs) :
    ∃ tl, qs = liftFrom (-d1) (W 0) :: tl := by
  unfold runBlock at hr; dsimp only at hr
  rw [decide_eq_false (by grind : ¬ (p < p_star))] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · split at hr
    · cases h : runBlock (m + 3) _ _ with
      | none => rw [h] at hr; simp at hr
      | some t => rw [h] at hr; simp at hr; exact ⟨t, hr.symm⟩
    · simp at hr
  · split at hr
    · split at hr
      · cases h : stepOrd _ _ _ _ _ _ with
        | none => rw [h] at hr; simp at hr
        | some t => rw [h] at hr; simp only [Option.map_some, Option.some.injEq] at hr; exact ⟨_ :: t, hr.symm⟩
      · split at hr
        · cases h : stepOrd _ _ _ _ _ _ with
          | none => rw [h] at hr; simp at hr
          | some t =>
            rw [h] at hr; simp only [Option.map_some] at hr
            split at hr <;> (simp at hr; exact ⟨_ :: t, hr.2.symm⟩)
        · simp at hr
    · split at hr
      · split at hr
        · cases h : runBlock (m + 3) _ _ with
          | none => rw [h] at hr; simp at hr
          | some t => rw [h] at hr; simp at hr; exact ⟨t, hr.symm⟩
        · simp at hr
      · split at hr
        · split at hr
          · split at hr
            · cases h : runBlock (m + 2) _ _ with
              | none => rw [h] at hr; simp at hr
              | some t => rw [h] at hr; simp only [Option.map_some, Option.some.injEq] at hr; exact ⟨_ :: t, hr.symm⟩
            · simp at hr
          · simp at hr
        · simp at hr

set_option maxHeartbeats 600000 in
/-- Pivot payment for stepOrd. -/
theorem stepOrd_pivot_pays {n' M_mod idx : Nat} (hn : 1 ≤ n') (hM_mod : 1 ≤ M_mod) (hidx : idx < n' + 1)
    {M1 M2 C1 C2 : Rat} {W1 W2 W3 : Nat → Rat}
    {checkRet : Bool} {qs1 qs2 qs3 : List Rat} {a1 a2 a3 : Rat}
    (hMge1 : -1 / 12 ≤ M1) (hMle1 : M1 ≤ 11 / 240) (hCle1 : C1 ≤ 3 / 4)
    (hMge2 : -1 / 12 ≤ M2) (hMle2 : M2 ≤ 11 / 240) (hCle2 : C2 ≤ 3 / 4)
    (hM : Close3 M1 M2 M1 (6 / (J0 : Rat)))
    (hC2 : C2 ≤ M2 + 3 / 4)
    (hW : IsAP W1 W2 W3)
    (hmod : ModIntEq W1 W3 idx)
    (hgap : HasOddGap (W3 idx - W1 idx) M_mod)
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hrec : ∀ idx' p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3,
      idx' < n' →
      InStateI p1 → InStateI p2 →
      Close3 p1 p2 p1 (10 / (J0 : Rat)) →
      (n' ≥ 4 → SameSidePStar p1 p2 p1) →
      IsAP V1 V2 V3 →
      ModIntEq V1 V3 idx' →
      HasOddGap (V3 idx' - V1 idx') M_mod →
      0 ≤ b1 + b3 - 2 * b2 →
      runBlock n' p1 V1 = some t1 →
      runBlock n' p2 V2 = some t2 →
      runBlock n' p1 V3 = some t3 →
      (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤ blockScoreAux b1 t1 + blockScoreAux b3 t3 - 2 * blockScoreAux b2 t2)
    (hs1 : stepOrd M1 C1 W1 checkRet n' (runBlock n') = some qs1)
    (hs2 : stepOrd M2 C2 W2 checkRet n' (runBlock n') = some qs2)
    (hs3 : stepOrd M1 C1 W3 checkRet n' (runBlock n') = some qs3)
    (hcr : n' ≥ 4 → checkRet = true) :
    (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤ blockScoreAux a1 qs1 + blockScoreAux a3 qs3 - 2 * blockScoreAux a2 qs2 := by
  obtain ⟨hl1, hq1⟩ := stepOrd_ok hMge1 hMle1 hCle1 (fun z W' tl hz h => runBlock_ok n' z W' tl hz h) hs1
  obtain ⟨hl2, hq2⟩ := stepOrd_ok hMge2 hMle2 hCle2 (fun z W' tl hz h => runBlock_ok n' z W' tl hz h) hs2
  obtain ⟨hl3, hq3⟩ := stepOrd_ok hMge1 hMle1 hCle1 (fun z W' tl hz h => runBlock_ok n' z W' tl hz h) hs3
  have h2M := two_div_Q2_le_two hM_mod
  obtain ⟨tl1, htl1⟩ := stepOrd_head hs1
  obtain ⟨tl2, htl2⟩ := stepOrd_head hs2
  obtain ⟨tl3, htl3⟩ := stepOrd_head hs3
  have hq1_r : -1 / 8 < liftFrom M1 (W1 0) ∧ liftFrom M1 (W1 0) < 7 / 8 := hq1 _ (by rw [htl1]; simp)
  have hq2_r : -1 / 8 < liftFrom M2 (W2 0) ∧ liftFrom M2 (W2 0) < 7 / 8 := hq2 _ (by rw [htl2]; simp)
  have hq3_r : -1 / 8 < liftFrom M1 (W3 0) ∧ liftFrom M1 (W3 0) < 7 / 8 := hq3 _ (by rw [htl3]; simp)
  rcases ap_int_cases hq1_r hq2_r hq3_r (liftFrom_ap_int (hW 0)) with hneg | hzero | hpos
  · exact False.elim (neg_carry_ord hn hMge1 hMle1 hCle1 hMge2 hCle2 hMge1 hMle1 hCle1 hM hC2 hW hs1 hs2 hs3 hneg)
  · by_cases hsep : 1 / (J0 : Rat) ≤ liftFrom M1 (W1 0) - liftFrom M1 (W3 0) ∨
                    1 / (J0 : Rat) ≤ liftFrom M1 (W3 0) - liftFrom M1 (W1 0)
    · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
      exact Rat.le_trans h2M (scoreAux_stopped tl1 tl2 tl3 _ _ _
        (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
        (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
        (fun x hx => hq1 x (by rw [htl1]; simp [hx]))
        (fun x hx => hq2 x (by rw [htl2]; simp [hx]))
        (fun x hx => hq3 x (by rw [htl3]; simp [hx]))
        (step_gap_pays ha hzero hsep))
    · have hqc := close3_of_zero_sep hzero hsep
      have hJ := invJ0_lt_eta
      rw [htl1, htl2, htl3]; simp only [blockScoreAux]
      cases idx with
      | zero =>
        have hacc := step_zero_pays ha (invM_nonneg hM_mod) hzero (liftFrom_gap (lo := M1) hgap)
        have hpay : (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤
            ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M1 (W1 0) + 1 / 8) * (liftFrom M1 (W1 0) + 1 / 8)) +
            ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M1 (W3 0) + 1 / 8) * (liftFrom M1 (W3 0) + 1 / 8)) -
            2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M2 (W2 0) + 1 / 8) * (liftFrom M2 (W2 0) + 1 / 8)) := by
          have := two_div_Q2_le_step hM_mod; grind
        apply Rat.le_trans (rat_le_min h2M hpay)
        unfold stepOrd at hs1 hs2 hs3; dsimp only at hs1 hs2 hs3
        split at hs1
        · rename_i hc1; have hc1' := of_decide_eq_true hc1; have hml1 := rat_min_le_left (M1 + 1 / 2) C1
          split at hs1
          · rename_i hret1
            cases hr1 : runBlock n' _ _ with
            | none => rw [hr1] at hs1; simp at hs1
            | some r1 =>
              rw [hr1, htl1] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
              have he1 : r1 = tl1 := hs1.2; subst he1
              split at hs2
              · rename_i hc2; split at hs2
                · rename_i hret2
                  cases hr2 : runBlock n' _ _ with
                  | none => rw [hr2] at hs2; simp at hs2
                  | some r2 =>
                    rw [hr2, htl2] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                    have he2 : r2 = tl2 := hs2.2; subst he2
                    split at hs3
                    · rename_i hc3; split at hs3
                      · rename_i hret3
                        cases hr3 : runBlock n' _ _ with
                        | none => rw [hr3] at hs3; simp at hs3
                        | some r3 =>
                          rw [hr3, htl3] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                          have he3 : r3 = tl3 := hs3.2; subst he3
                          obtain ⟨_, hz1⟩ := ord_L_range hMge1 hMle1 hCle1 hc1'
                          obtain ⟨_, hz2⟩ := ord_L_range hMge2 hMle2 hCle2 (of_decide_eq_true hc2)
                          obtain ⟨_, hz3⟩ := ord_L_range hMge1 hMle1 hCle1 (of_decide_eq_true hc3)
                          have hzc := close3_ZL hqc
                          have hss : n' ≥ 4 → SameSidePStar _ _ _ := fun hn4 => by
                            have hct := hcr hn4; subst hct
                            simp only [Bool.not_true, Bool.false_or, returnOk, hn4, ↓reduceIte] at hret1 hret2 hret3
                            exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                          exact runBlock_sync_mono n' _ _ _ _ _ _ r1 r2 r3 _ _ _ hz1 hz2 hz3 hzc hss
                            (isAP_tailL hW (by unfold ZL; grind))
                            (Rat.le_trans (two_div_Q2_nonneg hM_mod) hpay) hr1 hr2 hr3
                      · simp at hs3
                    · split at hs3
                      · rename_i _ hc3; exfalso; have := (of_decide_eq_true hc3).1; unfold Close3 at hM hqc; grind
                      · simp at hs3
                · simp at hs2
              · split at hs2
                · rename_i _ hc2; exfalso; have := (of_decide_eq_true hc2).1; unfold Close3 at hM hqc; grind
                · simp at hs2
          · simp at hs1
        · split at hs1
          · rename_i _ hc1; have hc1' := of_decide_eq_true hc1
            split at hs1
            · rename_i hret1
              cases hr1 : runBlock n' _ _ with
              | none => rw [hr1] at hs1; simp at hs1
              | some r1 =>
                rw [hr1, htl1] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
                have he1 : r1 = tl1 := hs1.2; subst he1
                split at hs2
                · rename_i hc2; exfalso; have := (of_decide_eq_true hc2).2; have := rat_min_le_left (M2 + 1 / 2) C2; unfold Close3 at hM hqc; grind
                · split at hs2
                  · rename_i _ hc2; split at hs2
                    · rename_i hret2
                      cases hr2 : runBlock n' _ _ with
                      | none => rw [hr2] at hs2; simp at hs2
                      | some r2 =>
                        rw [hr2, htl2] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                        have he2 : r2 = tl2 := hs2.2; subst he2
                        split at hs3
                        · rename_i hc3; exfalso; have := (of_decide_eq_true hc3).2; have := rat_min_le_left (M1 + 1 / 2) C1; unfold Close3 at hM hqc; grind
                        · split at hs3
                          · rename_i _ hc3; split at hs3
                            · rename_i hret3
                              cases hr3 : runBlock n' _ _ with
                              | none => rw [hr3] at hs3; simp at hs3
                              | some r3 =>
                                rw [hr3, htl3] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                                have he3 : r3 = tl3 := hs3.2; subst he3
                                obtain ⟨_, hz1⟩ := ord_H_range hMge1 hCle1 hc1'
                                obtain ⟨_, hz2⟩ := ord_H_range hMge2 hCle2 (of_decide_eq_true hc2)
                                obtain ⟨_, hz3⟩ := ord_H_range hMge1 hCle1 (of_decide_eq_true hc3)
                                have hzc := close3_ZH hqc
                                have hss : n' ≥ 4 → SameSidePStar _ _ _ := fun hn4 => by
                                  have hct := hcr hn4; subst hct
                                  simp only [Bool.not_true, Bool.false_or, returnOk, hn4, ↓reduceIte] at hret1 hret2 hret3
                                  exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                exact runBlock_sync_mono n' _ _ _ _ _ _ r1 r2 r3 _ _ _ hz1 hz2 hz3 hzc hss
                                  (isAP_tailH hW (by unfold ZH; grind))
                                  (Rat.le_trans (two_div_Q2_nonneg hM_mod) hpay) hr1 hr2 hr3
                            · simp at hs3
                          · simp at hs3
                    · simp at hs2
                  · simp at hs2
            · simp at hs1
          · simp at hs1
      | succ idx' =>
        have hqeq : liftFrom M1 (W3 0) = liftFrom M1 (W1 0) := liftFrom_eq_of_modInt (hmod 0 (by omega))
        have hacc := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) hzero (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
        have ha'0 : 0 ≤
            ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M1 (W1 0) + 1 / 8) * (liftFrom M1 (W1 0) + 1 / 8)) +
            ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M1 (W3 0) + 1 / 8) * (liftFrom M1 (W3 0) + 1 / 8)) -
            2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M2 (W2 0) + 1 / 8) * (liftFrom M2 (W2 0) + 1 / 8)) := by grind
        unfold stepOrd at hs1 hs2 hs3; dsimp only at hs1 hs2 hs3
        split at hs1
        · rename_i hc1; have hc1' := of_decide_eq_true hc1; have hml1 := rat_min_le_left (M1 + 1 / 2) C1
          split at hs1
          · rename_i hret1
            cases hr1 : runBlock n' _ _ with
            | none => rw [hr1] at hs1; simp at hs1
            | some r1 =>
              rw [hr1, htl1] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
              have he1 : r1 = tl1 := hs1.2; subst he1
              split at hs2
              · rename_i hc2; split at hs2
                · rename_i hret2
                  cases hr2 : runBlock n' _ _ with
                  | none => rw [hr2] at hs2; simp at hs2
                  | some r2 =>
                    rw [hr2, htl2] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                    have he2 : r2 = tl2 := hs2.2; subst he2
                    rw [hqeq] at hs3; rw [hc1, hret1] at hs3; simp only [↓reduceIte] at hs3
                    cases hr3 : runBlock n' _ _ with
                    | none => rw [hr3] at hs3; simp at hs3
                    | some r3 =>
                      rw [hr3, htl3, hqeq] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                      have he3 : r3 = tl3 := hs3.2; subst he3
                      obtain ⟨_, hz1⟩ := ord_L_range hMge1 hMle1 hCle1 hc1'
                      obtain ⟨_, hz2⟩ := ord_L_range hMge2 hMle2 hCle2 (of_decide_eq_true hc2)
                      have hzc : Close3 (ZL (liftFrom M1 (W1 0))) (ZL (liftFrom M2 (W2 0))) (ZL (liftFrom M1 (W1 0))) (10 / (J0 : Rat)) := by
                        rw [hqeq] at hqc; exact close3_ZL hqc
                      have hss : n' ≥ 4 → SameSidePStar _ _ _ := fun hn4 => by
                        have hct := hcr hn4; subst hct
                        simp only [Bool.not_true, Bool.false_or, returnOk, hn4, ↓reduceIte] at hret1 hret2
                        exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret1)
                      have hgap' : HasOddGap (tailL (ZL (liftFrom M1 (W1 0))) (shift1 W3) idx' -
                          tailL (ZL (liftFrom M1 (W1 0))) (shift1 W1) idx') M_mod := by
                        have heq : tailL (ZL (liftFrom M1 (W1 0))) (shift1 W3) idx' -
                            tailL (ZL (liftFrom M1 (W1 0))) (shift1 W1) idx' = W3 (idx' + 1) - W1 (idx' + 1) := by
                          unfold tailL shift1; grind
                        rw [heq]; exact hgap
                      exact hrec idx' _ _ _ _ _ r1 r2 r3 _ _ _ (by omega) hz1 hz2 hzc hss
                        (isAP_tailL hW (by unfold ZL; grind)) (modIntEq_tailL hmod) hgap' ha'0 hr1 hr2 hr3
                · simp at hs2
              · split at hs2
                · rename_i _ hc2; exfalso; have := (of_decide_eq_true hc2).1; unfold Close3 at hM hqc; grind
                · simp at hs2
          · simp at hs1
        · split at hs1
          · rename_i hn1 hc1; have hc1' := of_decide_eq_true hc1
            split at hs1
            · rename_i hret1
              cases hr1 : runBlock n' _ _ with
              | none => rw [hr1] at hs1; simp at hs1
              | some r1 =>
                rw [hr1, htl1] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
                have he1 : r1 = tl1 := hs1.2; subst he1
                split at hs2
                · rename_i hc2; exfalso; have := (of_decide_eq_true hc2).2; have := rat_min_le_left (M2 + 1 / 2) C2; unfold Close3 at hM hqc; grind
                · split at hs2
                  · rename_i _ hc2; split at hs2
                    · rename_i hret2
                      cases hr2 : runBlock n' _ _ with
                      | none => rw [hr2] at hs2; simp at hs2
                      | some r2 =>
                        rw [hr2, htl2] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                        have he2 : r2 = tl2 := hs2.2; subst he2
                        rw [hqeq] at hs3; rw [decide_eq_false (fun h => hn1 (decide_eq_true h))] at hs3
                        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                        rw [hc1, hret1] at hs3; simp only [↓reduceIte] at hs3
                        cases hr3 : runBlock n' _ _ with
                        | none => rw [hr3] at hs3; simp at hs3
                        | some r3 =>
                          rw [hr3, htl3, hqeq] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                          have he3 : r3 = tl3 := hs3.2; subst he3
                          obtain ⟨_, hz1⟩ := ord_H_range hMge1 hCle1 hc1'
                          obtain ⟨_, hz2⟩ := ord_H_range hMge2 hCle2 (of_decide_eq_true hc2)
                          have hzc : Close3 (ZH (liftFrom M1 (W1 0))) (ZH (liftFrom M2 (W2 0))) (ZH (liftFrom M1 (W1 0))) (10 / (J0 : Rat)) := by
                            rw [hqeq] at hqc; exact close3_ZH hqc
                          have hss : n' ≥ 4 → SameSidePStar _ _ _ := fun hn4 => by
                            have hct := hcr hn4; subst hct
                            simp only [Bool.not_true, Bool.false_or, returnOk, hn4, ↓reduceIte] at hret1 hret2
                            exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret1)
                          have hgap' : HasOddGap (tailH (ZH (liftFrom M1 (W1 0))) (shift1 W3) idx' -
                              tailH (ZH (liftFrom M1 (W1 0))) (shift1 W1) idx') M_mod := by
                            have heq : tailH (ZH (liftFrom M1 (W1 0))) (shift1 W3) idx' -
                                tailH (ZH (liftFrom M1 (W1 0))) (shift1 W1) idx' = -2 * (W3 (idx' + 1) - W1 (idx' + 1)) := by
                              unfold tailH shift1; grind
                            rw [heq]; exact hasOddGap_mul_neg_two hgap
                          exact hrec idx' _ _ _ _ _ r1 r2 r3 _ _ _ (by omega) hz1 hz2 hzc hss
                            (isAP_tailH hW (by unfold ZH; grind)) (modIntEq_tailH hmod) hgap' ha'0 hr1 hr2 hr3
                    · simp at hs2
                  · simp at hs2
            · simp at hs1
          · simp at hs1
  · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
    exact Rat.le_trans h2M (scoreAux_stopped tl1 tl2 tl3 _ _ _
      (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
      (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
      (fun x hx => hq1 x (by rw [htl1]; simp [hx]))
      (fun x hx => hq2 x (by rw [htl2]; simp [hx]))
      (fun x hx => hq3 x (by rw [htl3]; simp [hx]))
      (step_wrap_pays ha hq2_r hpos))

set_option maxHeartbeats 600000 in
/-- Standalone helper: Seam pivot payment for idx' ≥ 0 (i.e. original idx = idx' + 1, so q1 = q2 = q3). -/
private theorem rat_eq_of_eq_zero {x y z : Rat} (h1 : z = x) (h2 : x + z - 2 * y = 0) : x = y := by grind

private theorem isAP_tailHighFold_eq {r u : Rat} {W1 W2 W3 : Nat → Rat} (hW : IsAP W1 W2 W3) :
    IsAP (tailHighFold r (seamYV r u) W1) (tailHighFold r (seamYV r u) W2) (tailHighFold r (seamYV r u) W3) := by
  intro k; obtain ⟨m, hm⟩ := hW (k + 2); refine ⟨-2 * m, ?_⟩; unfold tailHighFold; push_cast; grind

private theorem isAP_tailL_shift1_eq {z : Rat} {W1 W2 W3 : Nat → Rat} (hW : IsAP W1 W2 W3) :
    IsAP (tailL z (shift1 W1)) (tailL z (shift1 W2)) (tailL z (shift1 W3)) := by
  intro k; obtain ⟨m, hm⟩ := hW (k + 1); refine ⟨m, ?_⟩; unfold tailL shift1; grind

theorem enlarged_seam_pivot_pays {m M_mod idx' : Nat} (hM_mod : 1 ≤ M_mod) (hidx : idx' < m + 3)
    {q : Rat} {W1 W2 W3 : Nat → Rat} {tl1 tl2 tl3 : List Rat} {a1 a2 a3 : Rat}
    (hc : 486 / 1000 + eta < q ∧ q < 522 / 1000 - eta)
    (hW : IsAP W1 W2 W3)
    (hmod : ModIntEq W1 W3 (idx' + 1))
    (hgap : HasOddGap (W3 (idx' + 1) - W1 (idx' + 1)) M_mod)
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hl1 : tl1.length = m + 3) (hl2 : tl2.length = m + 3) (hl3 : tl3.length = m + 3)
    (htl1 : ∀ x ∈ tl1, -1 / 8 < x ∧ x < 7 / 8)
    (htl2 : ∀ x ∈ tl2, -1 / 8 < x ∧ x < 7 / 8)
    (htl3 : ∀ x ∈ tl3, -1 / 8 < x ∧ x < 7 / 8)
    (hrec : ∀ idx'' p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3,
      idx'' < m + 1 →
      InStateI p1 → InStateI p2 →
      Close3 p1 p2 p1 (10 / (J0 : Rat)) →
      (m + 1 ≥ 4 → SameSidePStar p1 p2 p1) →
      IsAP V1 V2 V3 →
      ModIntEq V1 V3 idx'' →
      HasOddGap (V3 idx'' - V1 idx'') M_mod →
      0 ≤ b1 + b3 - 2 * b2 →
      runBlock (m + 1) p1 V1 = some t1 →
      runBlock (m + 1) p2 V2 = some t2 →
      runBlock (m + 1) p1 V3 = some t3 →
      (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤ blockScoreAux b1 t1 + blockScoreAux b3 t3 - 2 * blockScoreAux b2 t2)
    (hs1 :
      let r := q - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if isSheetZero r (W1 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W1) true (m + 1) (runBlock (m + 1))).map (fun tl => q :: u :: tl)
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) then
        if (if isSheetZero r (W1 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W1) true (m + 1) (runBlock (m + 1))).map (fun tl => q :: u :: tl)
        else none
      else none) = some (q :: tl1))
    (hs2 :
      let r := q - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if isSheetZero r (W2 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W2) true (m + 1) (runBlock (m + 1))).map (fun tl => q :: u :: tl)
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) then
        if (if isSheetZero r (W2 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W2) true (m + 1) (runBlock (m + 1))).map (fun tl => q :: u :: tl)
        else none
      else none) = some (q :: tl2))
    (hs3 :
      let r := q - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if isSheetZero r (W3 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W3) true (m + 1) (runBlock (m + 1))).map (fun tl => q :: u :: tl)
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) then
        if (if isSheetZero r (W3 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W3) true (m + 1) (runBlock (m + 1))).map (fun tl => q :: u :: tl)
        else none
      else none) = some (q :: tl3)) :
    (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤ blockScoreAux a1 tl1 + blockScoreAux a3 tl3 - 2 * blockScoreAux a2 tl2 := by
  dsimp only at hs1 hs2 hs3
  have h2M := two_div_Q2_le_two hM_mod
  have hJ := invJ0_lt_eta
  have hJp := invJ0_pos
  have hrc : Close3 (q - 1 / 2) (q - 1 / 2) (q - 1 / 2) (1 / (J0 : Rat)) := ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  have hu_ap_in : ∃ k : Int,
      (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) +
      (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) -
      2 * (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) = (k : Rat) := by
    obtain ⟨kw, hkw⟩ := hW 1; refine ⟨2 * kw, ?_⟩; push_cast; grind
  have hheadS : ∀ (W : Nat → Rat) (tl : List Rat),
      let r := q - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) = true then
        Option.map (fun tl => q :: u :: tl)
          (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
            (if isSheetZero r (W 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
            (tailLowFold r (seamXD r u) W) true (m + 1) (runBlock (m + 1)))
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) = true then
        if (if isSheetZero r (W 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) = true then
          Option.map (fun tl => q :: u :: tl)
            (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
              (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)))
        else none
      else none) = some (q :: tl) →
      ∃ tl', tl = u :: tl' := by
    intro W tl r u hs
    split at hs
    · cases h : stepOrd _ _ _ _ _ _ with
      | none => rw [h] at hs; simp at hs
      | some t => rw [h] at hs; simp at hs; exact ⟨t, hs.symm⟩
    · split at hs
      · cases h : stepOrd _ _ _ _ _ _ with
        | none => rw [h] at hs; simp at hs
        | some t =>
          rw [h] at hs; simp only [Option.map_some] at hs
          split at hs <;> (simp at hs; exact ⟨t, hs.2.symm⟩)
      · simp at hs
  obtain ⟨s1, hs1_eq⟩ := hheadS W1 tl1 hs1
  obtain ⟨s2, hs2_eq⟩ := hheadS W2 tl2 hs2
  obtain ⟨s3, hs3_eq⟩ := hheadS W3 tl3 hs3
  have hu1_r : -1 / 8 < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
      liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < 7 / 8 := htl1 _ (by rw [hs1_eq]; simp)
  have hu2_r : -1 / 8 < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
      liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < 7 / 8 := htl2 _ (by rw [hs2_eq]; simp)
  have hu3_r : -1 / 8 < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
      liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < 7 / 8 := htl3 _ (by rw [hs3_eq]; simp)
  rcases ap_int_cases hu1_r hu2_r hu3_r (liftFrom_ap_int hu_ap_in) with huneg | huzero | hupos
  · -- Negative angular carry impossible
    exfalso
    have hL_pos : 39 / 100 < seamL (q - 1 / 2) := by unfold seamL L0 b_c g_c eta at *; grind
    have hL_lt1 : seamL (q - 1 / 2) < 1 / 2 := by unfold seamL L0 b_c g_c eta at *; grind
    have hu1_gt : eta < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) := by
      split at hs1; · rename_i h; exact (of_decide_eq_true h).1
      · split at hs1; · rename_i _ h; have := (of_decide_eq_true h).1; grind
        · simp at hs1
    have hu3_gt : eta < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) := by
      split at hs3; · rename_i h; exact (of_decide_eq_true h).1
      · split at hs3; · rename_i _ h; have := (of_decide_eq_true h).1; grind
        · simp at hs3
    have hu2_lt : liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < seamU (q - 1 / 2) - eta := by
      split at hs2; · rename_i h; have := (of_decide_eq_true h).2; unfold seamU; grind
      · split at hs2; · rename_i _ h; exact (of_decide_eq_true h).2
        · simp at hs2
    have hu1_low : eta < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < seamL (q - 1 / 2) - eta := by
      unfold seamU at hu2_lt; grind
    have hu3_low : eta < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < seamL (q - 1 / 2) - eta := by
      unfold seamU at hu2_lt; grind
    have hu2_high : seamL (q - 1 / 2) + eta < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < seamU (q - 1 / 2) - eta := by
      unfold seamU at *; grind
    rw [decide_eq_true hu1_low] at hs1; simp only [↓reduceIte] at hs1
    rw [decide_eq_true hu3_low] at hs3; simp only [↓reduceIte] at hs3
    have hnotL2 : ¬ (eta < liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∧
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) < seamL (q - 1 / 2) - eta) := by
      unfold eta; grind
    rw [decide_eq_false hnotL2] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    rw [decide_eq_true hu2_high] at hs2; simp only [↓reduceIte] at hs2
    cases hst1 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
    | none => rw [hst1] at hs1; simp at hs1
    | some t1 =>
      cases hst3 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
      | none => rw [hst3] at hs3; simp at hs3
      | some t3 =>
        have hst2_ex : ∃ t2, stepOrd (m_floor (seamY (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))))
            (C_cap (seamY (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))))
            (tailHighFold (q - 1 / 2) (seamYV (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W2)
            true (m + 1) (runBlock (m + 1)) = some t2 := by
          cases hst2 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
          | none => rw [hst2] at hs2; simp at hs2
          | some t2 => exact ⟨t2, rfl⟩
        obtain ⟨t2, hst2⟩ := hst2_ex
        exact neg_carry_angular hc hc hc (by grind) hW hu1_low hu3_low hu2_high huneg hst1 hst3 hst2
  · by_cases husep : 1 / (J0 : Rat) ≤
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) -
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) ∨
        1 / (J0 : Rat) ≤
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) -
        liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2))))
    · rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
      exact Rat.le_trans h2M (scoreAux_stopped s1 s2 s3 _ _ _
        (by rw [hs1_eq] at hl1; rw [hs2_eq] at hl2; simp at hl1 hl2; omega)
        (by rw [hs3_eq] at hl3; rw [hs2_eq] at hl2; simp at hl3 hl2; omega)
        (fun x hx => htl1 x (by rw [hs1_eq]; simp [hx]))
        (fun x hx => htl2 x (by rw [hs2_eq]; simp [hx]))
        (fun x hx => htl3 x (by rw [hs3_eq]; simp [hx]))
        (step_gap_pays ha huzero husep))
    · have huc := close3_of_zero_sep huzero husep
      rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
      cases idx' with
      | zero =>
        -- idx = 1: u3 - u1 ≡ 2*(W3 1 - W1 1) (mod 1) has odd gap ≥ 1/M_mod!
        have hugap : HasOddGap
            ((seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) -
             (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2))))) M_mod := by
          have heq : (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) -
              (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) =
              2 * (W3 1 - W1 1) := by grind
          rw [heq]; exact hasOddGap_mul_two hgap
        have hacc := step_zero_pays ha (invM_nonneg hM_mod) huzero (liftFrom_gap (lo := 0) hugap)
        have hpay : (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤
            ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8)) +
            ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8)) -
            2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8)) := by
          have := two_div_Q2_le_step hM_mod; grind
        apply Rat.le_trans (rat_le_min h2M hpay)
        -- Delegate remaining forced 3rd row to stepOrd_sync_mono!
        split at hs1
        · rename_i hu1c
          cases hst1 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
          | none => rw [hst1] at hs1; simp at hs1
          | some t1 =>
            rw [hst1, hs1_eq] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
            have he1 : t1 = s1 := hs1.2.2; subst he1
            split at hs2
            · rename_i hu2c
              cases hst2 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
              | none => rw [hst2] at hs2; simp at hs2
              | some t2 =>
                rw [hst2, hs2_eq] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                have he2 : t2 = s2 := hs2.2.2; subst he2
                split at hs3
                · rename_i hu3c
                  cases hst3 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
                  | none => rw [hst3] at hs3; simp at hs3
                  | some t3 =>
                    rw [hst3, hs3_eq] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                    have he3 : t3 = s3 := hs3.2.2; subst he3
                    obtain ⟨_, _, hM1ge, hM1le⟩ := seam_low_range hc (of_decide_eq_true hu1c)
                    obtain ⟨_, _, hM2ge, hM2le⟩ := seam_low_range hc (of_decide_eq_true hu2c)
                    obtain ⟨_, _, hM3ge, hM3le⟩ := seam_low_range hc (of_decide_eq_true hu3c)
                    have hC_le : ∀ (sh : Bool) (r u : Rat), (if sh then C_cap (seamX0 r u) else C_cap (seamX1 u)) ≤ 3 / 4 := by
                      intro sh r u; split <;> exact C_cap_le _
                    have hC2_add : ∀ (sh : Bool) (r u : Rat), (if sh then C_cap (seamX0 r u) else C_cap (seamX1 u)) ≤
                        max (m_floor (seamX0 r u)) (m_floor (seamX1 u)) + 3 / 4 := by
                      intro sh r u; split
                      · exact Rat.le_trans (C_cap_le_m_floor_add _) (by have := rat_le_max_left (m_floor (seamX0 r u)) (m_floor (seamX1 u)); grind)
                      · exact Rat.le_trans (C_cap_le_m_floor_add _) (by have := rat_le_max_right (m_floor (seamX0 r u)) (m_floor (seamX1 u)); grind)
                    exact stepOrd_sync_mono (by omega)
                      hM1ge hM1le (hC_le _ _ _) hM2ge hM2le (hC_le _ _ _) hM3ge hM3le (hC_le _ _ _)
                      (seam_X_close3 hrc huc) (hC2_add _ _ _)
                      (isAP_tailLowFold hW (by grind) huzero) (Rat.le_trans (two_div_Q2_nonneg hM_mod) hpay)
                      (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => runBlock_sync_mono (m + 1) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
                      hst1 hst2 hst3 (fun _ => rfl)
                · split at hs3
                  · rename_i _ hu3c; exfalso; have := (of_decide_eq_true hu3c).1; have := (of_decide_eq_true hu1c).2; unfold Close3 at huc; grind
                  · simp at hs3
            · split at hs2
              · rename_i _ hu2c; exfalso; have := (of_decide_eq_true hu2c).1; have := (of_decide_eq_true hu1c).2; unfold Close3 at huc; grind
              · simp at hs2
        · split at hs1
          · rename_i _ hu1c
            have hst_ex : ∀ (W : Nat → Rat) (s : List Rat),
                let r := q - 1 / 2
                let u := liftFrom 0 (seamC r - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
                (if (if isSheetZero r (W 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) = true then
                  Option.map (fun tl => q :: u :: tl)
                    (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                      (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)))
                else none) = some (q :: u :: s) →
                stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                  (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)) = some s := by
              intro W s r u hs
              cases h : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
              | none => rw [h] at hs; simp at hs
              | some t => rw [h] at hs; simp only [Option.map_some] at hs; split at hs <;> (simp at hs; rw [hs.2])
            rw [hs1_eq] at hs1; have hst1 := hst_ex W1 s1 hs1
            split at hs2
            · rename_i hu2c; exfalso; have := (of_decide_eq_true hu2c).2; have := (of_decide_eq_true hu1c).1; unfold Close3 at huc; grind
            · split at hs2
              · rename_i _ hu2c; rw [hs2_eq] at hs2; have hst2 := hst_ex W2 s2 hs2
                split at hs3
                · rename_i hu3c; exfalso; have := (of_decide_eq_true hu3c).2; have := (of_decide_eq_true hu1c).1; unfold Close3 at huc; grind
                · split at hs3
                  · rename_i _ hu3c; rw [hs3_eq] at hs3; have hst3 := hst_ex W3 s3 hs3
                    obtain ⟨_, _, hYI1⟩ := seam_high_range hc (of_decide_eq_true hu1c)
                    obtain ⟨_, _, hYI2⟩ := seam_high_range hc (of_decide_eq_true hu2c)
                    obtain ⟨_, _, hYI3⟩ := seam_high_range hc (of_decide_eq_true hu3c)
                    exact stepOrd_sync_mono (by omega)
                      (m_floor_ge hYI1) (m_floor_le hYI1) (C_cap_le _)
                      (m_floor_ge hYI2) (m_floor_le hYI2) (C_cap_le _)
                      (m_floor_ge hYI3) (m_floor_le hYI3) (C_cap_le _)
                      (m_floor_close3 (seam_Y_close3 hrc huc)) (C_cap_le_m_floor_add _)
                      (isAP_tailHighFold hW (by grind) huzero) (Rat.le_trans (two_div_Q2_nonneg hM_mod) hpay)
                      (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => runBlock_sync_mono (m + 1) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
                      hst1 hst2 hst3 (fun _ => rfl)
                  · simp at hs3
              · simp at hs2
          · simp at hs1
      | succ idx'' =>
        -- idx = idx'' + 2: W3 1 - W1 1 ∈ ℤ, so u3 = u1 and isSheetZero equal!
        have hueq : liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) =
            liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) := by
          obtain ⟨m1, hm1⟩ := hmod 1 (by omega)
          exact liftFrom_eq_of_modInt ⟨2 * m1, by push_cast; grind⟩
        have hsheq : isSheetZero (q - 1 / 2) (W3 1) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2))))) =
            isSheetZero (q - 1 / 2) (W1 1) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2))))) :=
          isSheetZero_eq_of_modInt (hmod 1 (by omega))
        have hacc := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) huzero (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
        have ha'0 : 0 ≤
            ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8)) +
            ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8)) -
            2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8) *
              (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))) + 1 / 8)) := by grind
        split at hs1
        · rename_i hu1c
          cases hst1 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
          | none => rw [hst1] at hs1; simp at hs1
          | some t1 =>
            rw [hst1, hs1_eq] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
            have he1 : t1 = s1 := hs1.2.2; subst he1
            split at hs2
            · rename_i hu2c
              cases hst2 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
              | none => rw [hst2] at hs2; simp at hs2
              | some t2 =>
                rw [hst2, hs2_eq] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                have he2 : t2 = s2 := hs2.2.2; subst he2
                rw [hueq] at hs3 hs3_eq; rw [hsheq, hu1c] at hs3; simp only [↓reduceIte] at hs3
                cases hst3 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
                | none => rw [hst3] at hs3; simp at hs3
                | some t3 =>
                  rw [hst3, hs3_eq] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                  have he3 : t3 = s3 := hs3.2.2; subst he3
                  obtain ⟨_, _, hM1ge, hM1le⟩ := seam_low_range hc (of_decide_eq_true hu1c)
                  obtain ⟨_, _, hM2ge, hM2le⟩ := seam_low_range hc (of_decide_eq_true hu2c)
                  have hC_le : ∀ (sh : Bool) (r u : Rat), (if sh then C_cap (seamX0 r u) else C_cap (seamX1 u)) ≤ 3 / 4 := by
                    intro sh r u; split <;> exact C_cap_le _
                  have hC2_add : ∀ (sh : Bool) (r u : Rat), (if sh then C_cap (seamX0 r u) else C_cap (seamX1 u)) ≤
                      max (m_floor (seamX0 r u)) (m_floor (seamX1 u)) + 3 / 4 := by
                    intro sh r u; split
                    · exact Rat.le_trans (C_cap_le_m_floor_add _) (by have := rat_le_max_left (m_floor (seamX0 r u)) (m_floor (seamX1 u)); grind)
                    · exact Rat.le_trans (C_cap_le_m_floor_add _) (by have := rat_le_max_right (m_floor (seamX0 r u)) (m_floor (seamX1 u)); grind)
                  have hMc := seam_X_close3 hrc (hueq ▸ huc)
                  have hgap' : HasOddGap (tailLowFold (q - 1 / 2) (seamXD (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W3 idx'' -
                      tailLowFold (q - 1 / 2) (seamXD (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W1 idx'') M_mod := by
                    have heq : tailLowFold (q - 1 / 2) (seamXD (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W3 idx'' -
                        tailLowFold (q - 1 / 2) (seamXD (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W1 idx'' = W3 (idx'' + 2) - W1 (idx'' + 2) := by
                      unfold tailLowFold; grind
                    rw [heq]; exact hgap
                  exact stepOrd_pivot_pays (by omega) hM_mod (by omega)
                    hM1ge hM1le (hC_le _ _ _) hM2ge hM2le (hC_le _ _ _) hMc (hC2_add _ _ _)
                    (by intro k; obtain ⟨mv, hmv⟩ := hW (k + 2); refine ⟨mv, ?_⟩; unfold tailLowFold seamXD; grind)
                    (modIntEq_tailLowFold hmod) hgap' ha'0 hrec hst1 hst2 hst3 (fun _ => rfl)
            · split at hs2
              · rename_i _ hu2c; exfalso; have := (of_decide_eq_true hu2c).1; have := (of_decide_eq_true hu1c).2; unfold Close3 at huc; grind
              · simp at hs2
        · split at hs1
          · rename_i hn1 hu1c
            have hst_ex : ∀ (W : Nat → Rat) (s : List Rat),
                let r := q - 1 / 2
                let u := liftFrom 0 (seamC r - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
                (if (if isSheetZero r (W 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) = true then
                  Option.map (fun tl => q :: u :: tl)
                    (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                      (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)))
                else none) = some (q :: u :: s) →
                stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                  (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)) = some s := by
              intro W s r u hs
              cases h : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
              | none => rw [h] at hs; simp at hs
              | some t => rw [h] at hs; simp only [Option.map_some] at hs; split at hs <;> (simp at hs; rw [hs.2])
            rw [hs1_eq] at hs1; have hst1 := hst_ex W1 s1 hs1
            split at hs2
            · rename_i hu2c; exfalso; have := (of_decide_eq_true hu2c).2; have := (of_decide_eq_true hu1c).1; unfold Close3 at huc; grind
            · split at hs2
              · rename_i _ hu2c; rw [hs2_eq] at hs2; have hst2 := hst_ex W2 s2 hs2
                rw [hueq] at hs3 hs3_eq
                rw [decide_eq_false (fun h => hn1 (decide_eq_true h))] at hs3
                simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                rw [hu1c] at hs3; simp only [↓reduceIte] at hs3
                have hst3 : stepOrd (m_floor (seamY (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2))))))) (C_cap (seamY (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))))
                    (tailHighFold (q - 1 / 2) (seamYV (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W3) true (m + 1) (runBlock (m + 1)) = some s3 := by
                  rw [hs3_eq] at hs3
                  cases h : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
                  | none => rw [h] at hs3; simp at hs3
                  | some t => rw [h] at hs3; simp only [Option.map_some] at hs3; split at hs3 <;> (simp at hs3; rw [hs3.2])
                obtain ⟨_, _, hYI1⟩ := seam_high_range hc (of_decide_eq_true hu1c)
                obtain ⟨_, _, hYI2⟩ := seam_high_range hc (of_decide_eq_true hu2c)
                have hMc := m_floor_close3 (seam_Y_close3 hrc (hueq ▸ huc))
                have hgap' : HasOddGap (tailHighFold (q - 1 / 2) (seamYV (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W3 idx'' -
                    tailHighFold (q - 1 / 2) (seamYV (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W1 idx'') M_mod := by
                  have heq : tailHighFold (q - 1 / 2) (seamYV (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W3 idx'' -
                      tailHighFold (q - 1 / 2) (seamYV (q - 1 / 2) (liftFrom 0 (seamC (q - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q - 1 / 2)))))) W1 idx'' = -2 * (W3 (idx'' + 2) - W1 (idx'' + 2)) := by
                    unfold tailHighFold; grind
                  rw [heq]; exact hasOddGap_mul_neg_two hgap
                exact stepOrd_pivot_pays (by omega) hM_mod (by omega)
                  (m_floor_ge hYI1) (m_floor_le hYI1) (C_cap_le _)
                  (m_floor_ge hYI2) (m_floor_le hYI2) (C_cap_le _)
                  hMc (C_cap_le_m_floor_add _)
                  (by rw [rat_eq_of_eq_zero hueq huzero]; exact isAP_tailHighFold_eq hW)
                  (modIntEq_tailHighFold hmod) hgap' ha'0 hrec hst1 hst2 hst3 (fun _ => rfl)
              · simp at hs2
          · simp at hs1
  · rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
    exact Rat.le_trans h2M (scoreAux_stopped s1 s2 s3 _ _ _
      (by rw [hs1_eq] at hl1; rw [hs2_eq] at hl2; simp at hl1 hl2; omega)
      (by rw [hs3_eq] at hl3; rw [hs2_eq] at hl2; simp at hl3 hl2; omega)
      (fun x hx => htl1 x (by rw [hs1_eq]; simp [hx]))
      (fun x hx => htl2 x (by rw [hs2_eq]; simp [hx]))
      (fun x hx => htl3 x (by rw [hs3_eq]; simp [hx]))
      (step_wrap_pays ha hu2_r hupos))

set_option maxHeartbeats 600000 in
/-- Conclusion 2: Pivot block pays ≥ 2 / M_mod^2. -/
theorem runBlock_pivot_pays : ∀ (n : Nat) (M_mod idx : Nat),
    1 ≤ M_mod → idx < n →
    ∀ (p1 p2 : Rat) (W1 W2 W3 : Nat → Rat) (qs1 qs2 qs3 : List Rat) (a1 a2 a3 : Rat),
    InStateI p1 → InStateI p2 →
    Close3 p1 p2 p1 (10 / (J0 : Rat)) →
    (n ≥ 4 → SameSidePStar p1 p2 p1) →
    IsAP W1 W2 W3 →
    ModIntEq W1 W3 idx →
    HasOddGap (W3 idx - W1 idx) M_mod →
    0 ≤ a1 + a3 - 2 * a2 →
    runBlock n p1 W1 = some qs1 →
    runBlock n p2 W2 = some qs2 →
    runBlock n p1 W3 = some qs3 →
    (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤
      blockScoreAux a1 qs1 + blockScoreAux a3 qs3 - 2 * blockScoreAux a2 qs2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M_mod idx hM_mod hidx p1 p2 W1 W2 W3 qs1 qs2 qs3 a1 a2 a3 hp1 hp2 hpc hss hW hmod hgap ha hr1 hr2 hr3
    have h2M := two_div_Q2_le_two hM_mod
    match n with
    | 0 => omega
    | 1 =>
      have hidx0 : idx = 0 := by omega
      subst hidx0
      unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
      split at hr1
      · split at hr2
        · split at hr3
          · rename_i hc1 hc2 hc3
            simp only [Option.some.injEq] at hr1 hr2 hr3
            subst hr1; subst hr2; subst hr3
            simp only [blockScoreAux]
            have h1 := of_decide_eq_true hc1; have h2 := of_decide_eq_true hc2; have h3 := of_decide_eq_true hc3
            obtain ⟨k, hk⟩ := liftFrom_ap_int (lo1 := 8/100) (lo2 := 8/100) (lo3 := 8/100) (hW 0)
            have hlo : (-1 : Int) < k := int_lt_of_rat_lt (by simpa using (by unfold eta at *; grind : (-1 : Rat) < (k : Rat)))
            have hhi : k < (1 : Int) := int_lt_of_rat_lt (by simpa using (by unfold eta at *; grind : (k : Rat) < (1 : Rat)))
            have hk0 : k = 0 := by omega
            subst hk0; simp at hk
            have hacc := step_zero_pays ha (invM_nonneg hM_mod) hk (liftFrom_gap (lo := 8/100) hgap)
            have := two_div_Q2_le_step hM_mod; grind
          · simp at hr3
        · simp at hr2
      · simp at hr1
    | 2 =>
      exact stepOrd_pivot_pays (by omega) hM_mod hidx
        (m_floor_ge hp1) (m_floor_le hp1) (C_cap_le p1)
        (m_floor_ge hp2) (m_floor_le hp2) (C_cap_le p2)
        (m_floor_close3 hpc) (C_cap_le_m_floor_add p2) hW hmod hgap ha
        (fun idx' p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3 hi => ih 1 (by omega) M_mod idx' hM_mod hi p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3)
        hr1 hr2 hr3 (by omega)
    | 3 =>
      exact stepOrd_pivot_pays (by omega) hM_mod hidx
        (m_floor_ge hp1) (m_floor_le hp1) (C_cap_le p1)
        (m_floor_ge hp2) (m_floor_le hp2) (C_cap_le p2)
        (m_floor_close3 hpc) (C_cap_le_m_floor_add p2) hW hmod hgap ha
        (fun idx' p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3 hi => ih 2 (by omega) M_mod idx' hM_mod hi p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3)
        hr1 hr2 hr3 (by omega)
    | m + 4 =>
      obtain ⟨hl1, hq1_all⟩ := runBlock_ok (m + 4) p1 W1 qs1 hp1 hr1
      obtain ⟨hl2, hq2_all⟩ := runBlock_ok (m + 4) p2 W2 qs2 hp2 hr2
      obtain ⟨hl3, hq3_all⟩ := runBlock_ok (m + 4) p1 W3 qs3 hp1 hr3
      rcases hss (by omega) with ⟨hp1l, hp2l, _⟩ | ⟨hp1g, hp2g, _⟩
      · unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
        rw [decide_eq_true hp1l] at hr1 hr3; rw [decide_eq_true hp2l] at hr2
        simp only [↓reduceIte] at hr1 hr2 hr3
        exact stepOrd_pivot_pays (by omega) hM_mod hidx
          (m_floor_ge hp1) (m_floor_le hp1) (C_cap_le p1)
          (m_floor_ge hp2) (m_floor_le hp2) (C_cap_le p2)
          (m_floor_close3 hpc) (C_cap_le_m_floor_add p2) hW hmod hgap ha
          (fun idx' p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3 hi => ih (m + 3) (by omega) M_mod idx' hM_mod hi p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3)
          hr1 hr2 hr3 (fun _ => rfl)
      · obtain ⟨tl1, htl1⟩ := enlarged_head hp1g hr1
        obtain ⟨tl2, htl2⟩ := enlarged_head hp2g hr2
        obtain ⟨tl3, htl3⟩ := enlarged_head hp1g hr3
        have hq1_r : -1 / 8 < liftFrom (-d1) (W1 0) ∧ liftFrom (-d1) (W1 0) < 7 / 8 := hq1_all _ (by rw [htl1]; simp)
        have hq2_r : -1 / 8 < liftFrom (-d1) (W2 0) ∧ liftFrom (-d1) (W2 0) < 7 / 8 := hq2_all _ (by rw [htl2]; simp)
        have hq3_r : -1 / 8 < liftFrom (-d1) (W3 0) ∧ liftFrom (-d1) (W3 0) < 7 / 8 := hq3_all _ (by rw [htl3]; simp)
        rcases ap_int_cases hq1_r hq2_r hq3_r (liftFrom_ap_int (hW 0)) with hneg | hzero | hpos
        · exact False.elim (neg_carry_enlarged hp1g hp2g hp1g hW hr1 hr2 hr3 hneg)
        · by_cases hsep : 1 / (J0 : Rat) ≤ liftFrom (-d1) (W1 0) - liftFrom (-d1) (W3 0) ∨
                          1 / (J0 : Rat) ≤ liftFrom (-d1) (W3 0) - liftFrom (-d1) (W1 0)
          · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
            exact Rat.le_trans h2M (scoreAux_stopped tl1 tl2 tl3 _ _ _
              (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
              (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
              (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
              (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
              (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
              (step_gap_pays ha hzero hsep))
          · have hqc := close3_of_zero_sep hzero hsep
            cases idx with
            | zero =>
              -- idx = 0: q3 - q1 has gap ≥ 1/M_mod, then runBlock_sync_mono preserves ≥ 2/M_mod^2!
              -- Even simpler: runBlock_sync_mono on step 0 would NOT use hgap, so we step once and apply sync_mono!
              -- Wait: we can prove a 10-line wrapper: at step 0, a1' + a3' - 2*a2' ≥ 2/M_mod^2!
              rw [htl1, htl2, htl3]; simp only [blockScoreAux]
              have hacc := step_zero_pays ha (invM_nonneg hM_mod) hzero (liftFrom_gap (lo := -d1) hgap)
              have hpay : (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤
                  ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W1 0) + 1 / 8) * (liftFrom (-d1) (W1 0) + 1 / 8)) +
                  ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W3 0) + 1 / 8) * (liftFrom (-d1) (W3 0) + 1 / 8)) -
                  2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W2 0) + 1 / 8) * (liftFrom (-d1) (W2 0) + 1 / 8)) := by
                have := two_div_Q2_le_step hM_mod; grind
              have hpay0 := Rat.le_trans (two_div_Q2_nonneg hM_mod) hpay
              apply Rat.le_trans (rat_le_min h2M hpay)
              unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
              rw [decide_eq_false (by grind : ¬ (p1 < p_star))] at hr1 hr3
              rw [decide_eq_false (by grind : ¬ (p2 < p_star))] at hr2
              simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3
              split at hr1
              · rename_i hc1; split at hr1
                · rename_i hret1
                  cases h1 : runBlock (m + 3) _ _ with
                  | none => rw [h1] at hr1; simp at hr1
                  | some r1 =>
                    rw [h1, htl1] at hr1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1
                    have he1 : r1 = tl1 := hr1.2; subst he1
                    split at hr2
                    · rename_i hc2; split at hr2
                      · rename_i hret2
                        cases h2 : runBlock (m + 3) _ _ with
                        | none => rw [h2] at hr2; simp at hr2
                        | some r2 =>
                          rw [h2, htl2] at hr2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr2
                          have he2 : r2 = tl2 := hr2.2; subst he2
                          split at hr3
                          · rename_i hc3; split at hr3
                            · rename_i hret3
                              cases h3 : runBlock (m + 3) _ _ with
                              | none => rw [h3] at hr3; simp at hr3
                              | some r3 =>
                                rw [h3, htl3] at hr3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr3
                                have he3 : r3 = tl3 := hr3.2; subst he3
                                obtain ⟨_, hz1⟩ := directL_range (of_decide_eq_true hc1)
                                obtain ⟨_, hz2⟩ := directL_range (of_decide_eq_true hc2)
                                obtain ⟨_, hz3⟩ := directL_range (of_decide_eq_true hc3)
                                have hzc := close3_ZL hqc
                                have hss' : m + 3 ≥ 4 → SameSidePStar _ _ _ := fun hm4 => by
                                  simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2 hret3
                                  exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                exact runBlock_sync_mono (m + 3) _ _ _ _ _ _ r1 r2 r3 _ _ _ hz1 hz2 hz3 hzc hss'
                                  (isAP_tailL hW (by unfold ZL; grind)) hpay0 h1 h2 h3
                            · simp at hr3
                          · exfalso; have := invJ0_lt_eta; have := of_decide_eq_true hc1; unfold Close3 at hqc
                            split at hr3; · rename_i _ h; have := (of_decide_eq_true h).1; grind
                            · split at hr3; · rename_i _ _ h; have := (of_decide_eq_true h).1; grind
                              · split at hr3; · rename_i _ _ _ h; have := (of_decide_eq_true h).1; grind
                                · simp at hr3
                      · simp at hr2
                    · exfalso; have := invJ0_lt_eta; have := of_decide_eq_true hc1; unfold Close3 at hqc
                      split at hr2; · rename_i _ h; have := (of_decide_eq_true h).1; grind
                      · split at hr2; · rename_i _ _ h; have := (of_decide_eq_true h).1; grind
                        · split at hr2; · rename_i _ _ _ h; have := (of_decide_eq_true h).1; grind
                          · simp at hr2
                · simp at hr1
              · split at hr1
                · rename_i _ hc1; have hc1' := of_decide_eq_true hc1
                  rw [decide_eq_false (enlarged_notD_of_seam hc1' hqc.1)] at hr2
                  rw [decide_eq_false (enlarged_notD_of_seam hc1' hqc.2.2)] at hr3
                  simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                  split at hr2
                  · rename_i hc2; split at hr3
                    · rename_i hc3
                      rw [htl1] at hr1; rw [htl2] at hr2; rw [htl3] at hr3
                      exact enlarged_seam_sync_mono hc1' (of_decide_eq_true hc2) (of_decide_eq_true hc3)
                        hzero hqc hW hpay0
                        (by rw [htl1] at hl1; simp at hl1; omega)
                        (by rw [htl2] at hl2; simp at hl2; omega)
                        (by rw [htl3] at hl3; simp at hl3; omega)
                        (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
                        (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
                        (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
                        (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => runBlock_sync_mono (m + 1) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
                        hr1 hr2 hr3
                    · exfalso; have := invJ0_lt_eta; unfold Close3 at hqc
                      split at hr3; · rename_i _ h; have := (of_decide_eq_true h).1; grind
                      · split at hr3; · rename_i _ _ h; have := (of_decide_eq_true h).1; grind
                        · simp at hr3
                  · exfalso; have := invJ0_lt_eta; unfold Close3 at hqc
                    split at hr2; · rename_i _ h; have := (of_decide_eq_true h).1; grind
                    · split at hr2; · rename_i _ _ h; have := (of_decide_eq_true h).1; grind
                      · simp at hr2
                · split at hr1
                  · rename_i _ _ hc1; have hc1' := of_decide_eq_true hc1
                    rw [decide_eq_false (enlarged_notDS_of_H hc1' hqc.1).1, decide_eq_false (enlarged_notDS_of_H hc1' hqc.1).2] at hr2
                    rw [decide_eq_false (enlarged_notDS_of_H hc1' hqc.2.2).1, decide_eq_false (enlarged_notDS_of_H hc1' hqc.2.2).2] at hr3
                    simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                    split at hr1
                    · rename_i hret1
                      cases h1 : runBlock (m + 3) _ _ with
                      | none => rw [h1] at hr1; simp at hr1
                      | some r1 =>
                        rw [h1, htl1] at hr1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1
                        have he1 : r1 = tl1 := hr1.2; subst he1
                        split at hr2
                        · rename_i hc2; split at hr2
                          · rename_i hret2
                            cases h2 : runBlock (m + 3) _ _ with
                            | none => rw [h2] at hr2; simp at hr2
                            | some r2 =>
                              rw [h2, htl2] at hr2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr2
                              have he2 : r2 = tl2 := hr2.2; subst he2
                              split at hr3
                              · rename_i hc3; split at hr3
                                · rename_i hret3
                                  cases h3 : runBlock (m + 3) _ _ with
                                  | none => rw [h3] at hr3; simp at hr3
                                  | some r3 =>
                                    rw [h3, htl3] at hr3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr3
                                    have he3 : r3 = tl3 := hr3.2; subst he3
                                    obtain ⟨_, hz1⟩ := ordH_enlarged_range hc1'
                                    obtain ⟨_, hz2⟩ := ordH_enlarged_range (of_decide_eq_true hc2)
                                    obtain ⟨_, hz3⟩ := ordH_enlarged_range (of_decide_eq_true hc3)
                                    have hzc := close3_ZH hqc
                                    have hss' : m + 3 ≥ 4 → SameSidePStar _ _ _ := fun hm4 => by
                                      simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2 hret3
                                      exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                    exact runBlock_sync_mono (m + 3) _ _ _ _ _ _ r1 r2 r3 _ _ _ hz1 hz2 hz3 hzc hss'
                                      (isAP_tailH hW (by unfold ZH; grind)) hpay0 h1 h2 h3
                                · simp at hr3
                              · split at hr3; · rename_i _ h; exfalso; have := invJ0_lt_eta; have := (of_decide_eq_true h).1; unfold Close3 at hqc; grind
                                · simp at hr3
                          · simp at hr2
                        · split at hr2; · rename_i _ h; exfalso; have := invJ0_lt_eta; have := (of_decide_eq_true h).1; unfold Close3 at hqc; grind
                          · simp at hr2
                    · simp at hr1
                  · split at hr1
                    · rename_i _ _ _ hc1; have hc1' := of_decide_eq_true hc1
                      rw [decide_eq_false (enlarged_notDSH_of_R hc1' hqc.1).1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.1).2.1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.1).2.2] at hr2
                      rw [decide_eq_false (enlarged_notDSH_of_R hc1' hqc.2.2).1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.2.2).2.1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.2.2).2.2] at hr3
                      simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                      split at hr2
                      · rename_i hc2; split at hr3
                        · rename_i hc3; split at hr1
                          · rename_i ht1c; split at hr1
                            · rename_i hret1
                              cases h1 : runBlock (m + 2) _ _ with
                              | none => rw [h1] at hr1; simp at hr1
                              | some s1 =>
                                rw [h1, htl1] at hr1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1
                                split at hr2
                                · rename_i ht2c; split at hr2
                                  · rename_i hret2
                                    cases h2 : runBlock (m + 2) _ _ with
                                    | none => rw [h2] at hr2; simp at hr2
                                    | some s2 =>
                                      rw [h2, htl2] at hr2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr2
                                      split at hr3
                                      · rename_i ht3c; split at hr3
                                        · rename_i hret3
                                          cases h3 : runBlock (m + 2) _ _ with
                                          | none => rw [h3] at hr3; simp at hr3
                                          | some s3 =>
                                            rw [h3, htl3] at hr3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr3
                                            exact enlarged_restr_sync_mono hc1' (of_decide_eq_true hc2) (of_decide_eq_true hc3)
                                              hzero hW hpay0
                                              (by rw [htl1] at hl1; simp at hl1; omega)
                                              (by rw [htl2] at hl2; simp at hl2; omega)
                                              (by rw [htl3] at hl3; simp at hl3; omega)
                                              (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
                                              (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
                                              (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
                                              (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => runBlock_sync_mono (m + 2) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
                                              (of_decide_eq_true ht1c) (of_decide_eq_true ht2c) (of_decide_eq_true ht3c)
                                              hret1 hret2 hret3 s1 s2 s3 hr1.2.symm hr2.2.symm hr3.2.symm h1 h2 h3
                                        · simp at hr3
                                      · simp at hr3
                                  · simp at hr2
                                · simp at hr2
                            · simp at hr1
                          · simp at hr1
                        · simp at hr3
                      · simp at hr2
                    · simp at hr1
            | succ idx' =>
              -- idx = idx' + 1: q3 = q1, and since q1 + q3 = 2*q2, q1 = q2 = q3!!
              have hqeq3 : liftFrom (-d1) (W3 0) = liftFrom (-d1) (W1 0) := liftFrom_eq_of_modInt (hmod 0 (by omega))
              have hqeq2 : liftFrom (-d1) (W2 0) = liftFrom (-d1) (W1 0) := by grind
              rw [htl1, htl2, htl3]; simp only [blockScoreAux]
              have hacc := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) hzero (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
              have ha'0 : 0 ≤
                  ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W1 0) + 1 / 8) * (liftFrom (-d1) (W1 0) + 1 / 8)) +
                  ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W3 0) + 1 / 8) * (liftFrom (-d1) (W3 0) + 1 / 8)) -
                  2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W2 0) + 1 / 8) * (liftFrom (-d1) (W2 0) + 1 / 8)) := by grind
              unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
              rw [decide_eq_false (by grind : ¬ (p1 < p_star))] at hr1 hr3
              rw [decide_eq_false (by grind : ¬ (p2 < p_star))] at hr2
              simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3
              rw [hqeq2] at hr2 htl2; rw [hqeq3] at hr3 htl3
              split at hr1
              · -- All Direct L
                rename_i hc1; rw [hc1] at hr2 hr3; simp only [↓reduceIte] at hr2 hr3
                split at hr1
                · rename_i hret1; rw [hret1] at hr2 hr3; simp only [↓reduceIte] at hr2 hr3
                  cases h1 : runBlock (m + 3) _ _ with
                  | none => rw [h1] at hr1; simp at hr1
                  | some r1 =>
                    cases h2 : runBlock (m + 3) _ _ with
                    | none => rw [h2] at hr2; simp at hr2
                    | some r2 =>
                      cases h3 : runBlock (m + 3) _ _ with
                      | none => rw [h3] at hr3; simp at hr3
                      | some r3 =>
                        rw [h1, htl1] at hr1; rw [h2, htl2] at hr2; rw [h3, htl3] at hr3
                        simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1 hr2 hr3
                        have he1 : r1 = tl1 := hr1.2; have he2 : r2 = tl2 := hr2.2; have he3 : r3 = tl3 := hr3.2
                        subst he1; subst he2; subst he3
                        obtain ⟨_, hz1⟩ := directL_range (of_decide_eq_true hc1)
                        have hzc : Close3 (ZL (liftFrom (-d1) (W1 0))) (ZL (liftFrom (-d1) (W1 0))) (ZL (liftFrom (-d1) (W1 0))) (10 / (J0 : Rat)) := by
                          have := invJ0_pos; exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
                        have hss' : m + 3 ≥ 4 → SameSidePStar _ _ _ := fun hm4 => by
                          simp only [returnOk, hm4, ↓reduceIte] at hret1
                          exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret1) (of_decide_eq_true hret1)
                        have hgap' : HasOddGap (tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W3) idx' -
                            tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W1) idx') M_mod := by
                          have heq : tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W3) idx' -
                              tailL (ZL (liftFrom (-d1) (W1 0))) (shift1 W1) idx' = W3 (idx' + 1) - W1 (idx' + 1) := by
                            unfold tailL shift1; grind
                          rw [heq]; exact hgap
                        exact ih (m + 3) (by omega) M_mod idx' hM_mod (by omega) _ _ _ _ _ r1 r2 r3 _ _ _
                          hz1 hz1 hzc hss' (isAP_tailL hW (by grind)) (modIntEq_tailL hmod) hgap' ha'0 h1 h2 h3
                · simp at hr1
              · rename_i hnD
                rw [decide_eq_false (fun h => hnD (decide_eq_true h))] at hr2 hr3
                simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                split at hr1
                · -- All Seam!
                  rename_i hc1; rw [hc1] at hr2 hr3; simp only [↓reduceIte] at hr2 hr3
                  rw [htl1] at hr1; rw [htl2] at hr2; rw [htl3] at hr3
                  exact enlarged_seam_pivot_pays hM_mod (by omega) (of_decide_eq_true hc1)
                    hW hmod hgap ha'0
                    (by rw [htl1] at hl1; simp at hl1; omega)
                    (by rw [htl2] at hl2; simp at hl2; omega)
                    (by rw [htl3] at hl3; simp at hl3; omega)
                    (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
                    (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
                    (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
                    (fun idx'' p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3 hi => ih (m + 1) (by omega) M_mod idx'' hM_mod hi p1 p2 V1 V2 V3 t1 t2 t3 b1 b2 b3)
                    hr1 hr2 hr3
                · rename_i hnS
                  rw [decide_eq_false (fun h => hnS (decide_eq_true h))] at hr2 hr3
                  simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                  split at hr1
                  · -- All Enlarged H!
                    rename_i hc1; rw [hc1] at hr2 hr3; simp only [↓reduceIte] at hr2 hr3
                    split at hr1
                    · rename_i hret1; rw [hret1] at hr2 hr3; simp only [↓reduceIte] at hr2 hr3
                      cases h1 : runBlock (m + 3) _ _ with
                      | none => rw [h1] at hr1; simp at hr1
                      | some r1 =>
                        cases h2 : runBlock (m + 3) _ _ with
                        | none => rw [h2] at hr2; simp at hr2
                        | some r2 =>
                          cases h3 : runBlock (m + 3) _ _ with
                          | none => rw [h3] at hr3; simp at hr3
                          | some r3 =>
                            rw [h1, htl1] at hr1; rw [h2, htl2] at hr2; rw [h3, htl3] at hr3
                            simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1 hr2 hr3
                            have he1 : r1 = tl1 := hr1.2; have he2 : r2 = tl2 := hr2.2; have he3 : r3 = tl3 := hr3.2
                            subst he1; subst he2; subst he3
                            obtain ⟨_, hz1⟩ := ordH_enlarged_range (of_decide_eq_true hc1)
                            have hzc : Close3 (ZH (liftFrom (-d1) (W1 0))) (ZH (liftFrom (-d1) (W1 0))) (ZH (liftFrom (-d1) (W1 0))) (10 / (J0 : Rat)) := by
                              have := invJ0_pos; exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
                            have hss' : m + 3 ≥ 4 → SameSidePStar _ _ _ := fun hm4 => by
                              simp only [returnOk, hm4, ↓reduceIte] at hret1
                              exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret1) (of_decide_eq_true hret1)
                            have hgap' : HasOddGap (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) idx' -
                                tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) idx') M_mod := by
                              have heq : tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) idx' -
                                  tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) idx' = -2 * (W3 (idx' + 1) - W1 (idx' + 1)) := by
                                unfold tailH shift1; grind
                              rw [heq]; exact hasOddGap_mul_neg_two hgap
                            exact ih (m + 3) (by omega) M_mod idx' hM_mod (by omega) _ _ _ _ _ r1 r2 r3 _ _ _
                              hz1 hz1 hzc hss' (isAP_tailH hW (by grind)) (modIntEq_tailH hmod) hgap' ha'0 h1 h2 h3
                    · simp at hr1
                  · rename_i hnH
                    rw [decide_eq_false (fun h => hnH (decide_eq_true h))] at hr2 hr3
                    simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                    split at hr1
                    · -- All Restricted!
                      rename_i hc1; rw [hc1] at hr2 hr3; simp only [↓reduceIte] at hr2 hr3
                      split at hr1
                      · rename_i ht1c; split at hr1
                        · rename_i hret1
                          cases h1 : runBlock (m + 2) _ _ with
                          | none => rw [h1] at hr1; simp at hr1
                          | some s1 =>
                            rw [h1, htl1] at hr1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1
                            split at hr2
                            · rename_i ht2c; split at hr2
                              · rename_i hret2
                                cases h2 : runBlock (m + 2) _ _ with
                                | none => rw [h2] at hr2; simp at hr2
                                | some s2 =>
                                  rw [h2, htl2] at hr2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr2
                                  split at hr3
                                  · rename_i ht3c; split at hr3
                                    · rename_i hret3
                                      cases h3 : runBlock (m + 2) _ _ with
                                      | none => rw [h3] at hr3; simp at hr3
                                      | some s3 =>
                                        rw [h3, htl3] at hr3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr3
                                        rw [← hr1.2, ← hr2.2, ← hr3.2]; simp only [blockScoreAux]
                                        have hW_H := isAP_tailH (z1 := ZH (liftFrom (-d1) (W1 0))) (z2 := ZH (liftFrom (-d1) (W1 0))) (z3 := ZH (liftFrom (-d1) (W1 0))) hW (by grind)
                                        obtain ⟨kt, hkt⟩ := liftFrom_ap_int
                                          (lo1 := j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4))
                                          (lo2 := j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4))
                                          (lo3 := j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (hW_H 0)
                                        have ht1' := of_decide_eq_true ht1c; have ht2' := of_decide_eq_true ht2c; have ht3' := of_decide_eq_true ht3c
                                        have hc1' := of_decide_eq_true hc1
                                        have ht_lo : (-1 : Int) < kt := int_lt_of_rat_lt (by
                                          have : (-1 : Rat) < (kt : Rat) := by unfold j_c H_c g_c b_c eta at *; grind
                                          simpa using this)
                                        have ht_hi : kt < (1 : Int) := int_lt_of_rat_lt (by
                                          have : (kt : Rat) < (1 : Rat) := by unfold j_c H_c g_c b_c eta at *; grind
                                          simpa using this)
                                        have hkt0 : kt = 0 := by omega
                                        subst hkt0; simp at hkt
                                        by_cases htsep : 1 / (J0 : Rat) ≤
                                            liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) -
                                            liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) ∨
                                            1 / (J0 : Rat) ≤
                                            liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) -
                                            liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0)
                                        · exact Rat.le_trans h2M (scoreAux_stopped s1 s2 s3 _ _ _
                                            (by rw [htl1, ← hr1.2] at hl1; rw [htl2, ← hr2.2] at hl2; simp at hl1 hl2; omega)
                                            (by rw [htl3, ← hr3.2] at hl3; rw [htl2, ← hr2.2] at hl2; simp at hl3 hl2; omega)
                                            (fun x hx => hq1_all x (by rw [htl1, ← hr1.2]; simp [hx]))
                                            (fun x hx => hq2_all x (by rw [htl2, ← hr2.2]; simp [hx]))
                                            (fun x hx => hq3_all x (by rw [htl3, ← hr3.2]; simp [hx]))
                                            (step_gap_pays ha'0 hkt htsep))
                                        · have htc := close3_of_zero_sep hkt htsep
                                          cases idx' with
                                          | zero =>
                                            have htgap : HasOddGap (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0 -
                                                tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) M_mod := by
                                              have heq : tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0 -
                                                  tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0 = -2 * (W3 1 - W1 1) := by
                                                unfold tailH shift1; grind
                                              rw [heq]; exact hasOddGap_mul_neg_two hgap
                                            have hacc2 := step_zero_pays ha'0 (invM_nonneg hM_mod) hkt (liftFrom_gap htgap)
                                            have hpay2 : (2 : Rat) / ((M_mod : Rat) * (M_mod : Rat)) ≤
                                                ((A_star : Rat) * ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W1 0) + 1 / 8) * (liftFrom (-d1) (W1 0) + 1 / 8)) +
                                                  ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) + 1 / 8) *
                                                  (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) + 1 / 8)) +
                                                ((A_star : Rat) * ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W3 0) + 1 / 8) * (liftFrom (-d1) (W3 0) + 1 / 8)) +
                                                  ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) + 1 / 8) *
                                                  (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) + 1 / 8)) -
                                                2 * ((A_star : Rat) * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W2 0) + 1 / 8) * (liftFrom (-d1) (W2 0) + 1 / 8)) +
                                                  ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W2) 0) + 1 / 8) *
                                                  (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W2) 0) + 1 / 8)) := by
                                              have := two_div_Q2_le_step hM_mod; grind
                                            apply Rat.le_trans (rat_le_min h2M hpay2)
                                            obtain ⟨_, _, hz1⟩ := restricted_range hc1' ht1'
                                            obtain ⟨_, _, hz2⟩ := restricted_range hc1' ht2'
                                            obtain ⟨_, _, hz3⟩ := restricted_range hc1' ht3'
                                            have hzc := close3_ZL htc
                                            have hss' : m + 2 ≥ 4 → SameSidePStar _ _ _ := fun hm4 => by
                                              simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2 hret3
                                              exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                            exact runBlock_sync_mono (m + 2) _ _ _ _ _ _ s1 s2 s3 _ _ _ hz1 hz2 hz3 hzc hss'
                                              (isAP_tailL hW_H (by unfold ZL; grind))
                                              (Rat.le_trans (two_div_Q2_nonneg hM_mod) hpay2) h1 h2 h3
                                          | succ idx'' =>
                                            have hteq : liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) =
                                                liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) :=
                                              liftFrom_eq_of_modInt (modIntEq_tailH hmod 0 (by omega))
                                            have hacc2 := step_zero_pays ha'0 (by grind : (0 : Rat) ≤ 0) hkt (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
                                            have ha''0 : 0 ≤
                                                ((A_star : Rat) * ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W1 0) + 1 / 8) * (liftFrom (-d1) (W1 0) + 1 / 8)) +
                                                  ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) + 1 / 8) *
                                                  (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0) + 1 / 8)) +
                                                ((A_star : Rat) * ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W3 0) + 1 / 8) * (liftFrom (-d1) (W3 0) + 1 / 8)) +
                                                  ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) + 1 / 8) *
                                                  (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3) 0) + 1 / 8)) -
                                                2 * ((A_star : Rat) * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W2 0) + 1 / 8) * (liftFrom (-d1) (W2 0) + 1 / 8)) +
                                                  ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W2) 0) + 1 / 8) *
                                                  (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W2) 0) + 1 / 8)) := by grind
                                            obtain ⟨_, _, hz1⟩ := restricted_range hc1' ht1'
                                            obtain ⟨_, _, hz2⟩ := restricted_range hc1' ht2'
                                            have hzc := close3_ZL (hteq ▸ htc)
                                            have hss' : m + 2 ≥ 4 → SameSidePStar _ _ _ := fun hm4 => by
                                              simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2
                                              exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret1)
                                            rw [hteq] at h3
                                            have hgap' : HasOddGap (tailL (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0))) (shift1 (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3))) idx'' -
                                                tailL (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0))) (shift1 (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1))) idx'') M_mod := by
                                              have heq : tailL (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0))) (shift1 (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W3))) idx'' -
                                                  tailL (ZL (liftFrom (j_c - 2 * g_c * (liftFrom (-d1) (W1 0) - 3 / 4)) (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1) 0))) (shift1 (tailH (ZH (liftFrom (-d1) (W1 0))) (shift1 W1))) idx'' = -2 * (W3 (idx'' + 2) - W1 (idx'' + 2)) := by
                                                unfold tailL tailH shift1; grind
                                              rw [heq]; exact hasOddGap_mul_neg_two hgap
                                            exact ih (m + 2) (by omega) M_mod idx'' hM_mod (by omega) _ _ _ _ _ s1 s2 s3 _ _ _
                                              hz1 hz2 hzc hss'
                                              (by rw [rat_eq_of_eq_zero hteq hkt]; exact isAP_tailL_shift1_eq hW_H)
                                              (modIntEq_tailL (modIntEq_tailH hmod)) hgap' ha''0 h1 h2 h3
                                    · simp at hr3
                                  · simp at hr3
                              · simp at hr2
                            · simp at hr2
                        · simp at hr1
                      · simp at hr1
                    · simp at hr1
        · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
          exact Rat.le_trans h2M (scoreAux_stopped tl1 tl2 tl3 _ _ _
            (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
            (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
            (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
            (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
            (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
            (step_wrap_pays ha hq2_r hpos))

-- === Multi-block assembly: family_pays ===

theorem Q_gt_one {t : Nat} (ht : 0 < t) : 1 < Q t := by
  unfold Q
  have hs : 0 < 20 * s * t := Nat.mul_pos (Nat.mul_pos (by decide) (by unfold s; decide)) ht
  have hp : 1 ≤ 2 ^ (20 * s * t) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 2 ≤ 2 ^ (20 * s * t) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 20 * s * t ≠ 0)
    rw [hk, Nat.pow_succ]
    have := Nat.one_le_pow k 2 (by decide)
    omega
  omega

theorem Q_odd {t : Nat} (ht : 0 < t) : ((Q t : Nat) : Int) % 2 = 1 := by
  unfold Q
  have hs : 0 < 20 * s * t := Nat.mul_pos (Nat.mul_pos (by decide) (by unfold s; decide)) ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 20 * s * t ≠ 0)
  rw [hk, Nat.pow_succ]
  push_cast
  omega

theorem rtotal_defect_ge (f1 f2 f3 : Nat → Rat) : ∀ (m : Nat) (b0 : Nat) (M : Rat),
    b0 < m →
    (∀ b < m, 0 ≤ f1 b + f3 b - 2 * f2 b) →
    M ≤ f1 b0 + f3 b0 - 2 * f2 b0 →
    M ≤ rtotal f1 m + rtotal f3 m - 2 * rtotal f2 m := by
  intro m
  induction m with
  | zero => intro b0 _ hb0; omega
  | succ m ih =>
    intro b0 M hb0 hall hM
    simp only [rtotal]
    by_cases he : b0 = m
    · subst he
      have hnn : ∀ k, (∀ b < k, 0 ≤ f1 b + f3 b - 2 * f2 b) → 0 ≤ rtotal f1 k + rtotal f3 k - 2 * rtotal f2 k := by
        intro k; induction k with
        | zero => intro _; simp [rtotal]; grind
        | succ k ihk =>
          intro hk; simp only [rtotal]
          have h1 := ihk (fun b hb => hk b (by omega))
          have h2 := hk k (by omega); grind
      have hprev := hnn b0 (fun b hb => hall b (by omega))
      grind
    · have hprev := ih b0 M (by omega) (fun b hb => hall b (by omega)) hM
      have hlast := hall m (by omega)
      grind

theorem family_pays (t N : Nat) (ht : 0 < t) (hN : N ≤ Q t ^ (s * 51 * t))
    (j : Nat) (_hj : j < B ^ (s * (51 * t))) :
    FoldAll.Pays N (familyF t N j) (familyH t j) 1 := by
  intro a b c hac hap hcN hfa hfb hfc
  have hQ1 : 1 < Q t := Q_gt_one ht
  have hQ1i : (1 : Int) < (Q t : Int) := by exact_mod_cast hQ1
  have hQodd : (Q t : Int) % 2 = 1 := Q_odd ht
  -- Extract acceptance of all 51*t blocks for a, b, c
  have hall_some : ∀ i, familyF t N j i = 1 → ∀ blk < 51 * t, ∃ qs, blockRes t j blk i = some qs := by
    intro i hfi blk hblk
    unfold familyF at hfi
    split at hfi
    · rename_i hcond
      have hsm := (allSome_iff (fun b => blockRes t j b i) (51 * t)).mp hcond.2 blk hblk
      cases hr : blockRes t j blk i with
      | none => rw [hr] at hsm; simp at hsm
      | some qs => exact ⟨qs, rfl⟩
    · omega
  -- Every block has nonnegative defect!
  have hblock_nn : ∀ blk < 51 * t,
      0 ≤ blockScoreVal t j blk a + blockScoreVal t j blk c - 2 * blockScoreVal t j blk b := by
    intro blk hblk
    obtain ⟨qa, hqa⟩ := hall_some a hfa blk hblk
    obtain ⟨qb, hqb⟩ := hall_some b hfb blk hblk
    obtain ⟨qc, hqc⟩ := hall_some c hfc blk hblk
    unfold blockScoreVal; rw [hqa, hqb, hqc]; simp only [optScore, blockScore]
    have h1I : InStateI (1 : Rat) := by unfold InStateI; grind
    have h1c : Close3 (1 : Rat) 1 1 (10 / (J0 : Rat)) := by
      have := invJ0_pos; exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
    have h1ss : s ≥ 4 → SameSidePStar (1 : Rat) 1 1 := fun _ => Or.inr (by unfold p_star; grind)
    have hAP : IsAP (blockInput t j blk a) (blockInput t j blk b) (blockInput t j blk c) := by
      intro r; refine ⟨0, ?_⟩; unfold blockInput
      have hapr : (a : Rat) + (c : Rat) - 2 * (b : Rat) = 0 := by
        have : (a : Rat) + (c : Rat) = 2 * (b : Rat) := by exact_mod_cast hap
        grind
      grind
    have hsync := runBlock_sync_mono s 1 1 1 _ _ _ qa qb qc 0 0 0 h1I h1I h1I h1c h1ss hAP (by grind) hqa hqb hqc
    have hm0 : min (2 : Rat) (0 + 0 - 2 * 0) = 0 := by
      change (if (2 : Rat) ≤ 0 + 0 - 2 * 0 then 2 else 0 + 0 - 2 * 0) = 0; grind
    rw [hm0] at hsync; exact hsync
  -- Find the pivot column e < s * (51 * t) for t_step = c - b!
  let t_step : Int := (c : Int) - (b : Int)
  have ht_pos : 0 < t_step := by dsimp only [t_step]; omega
  have ht_lt : t_step < ((Q t : Int) ^ (s * (51 * t))) := by
    have hD : s * 51 * t = s * (51 * t) := Nat.mul_assoc s 51 t
    have hcn : c < Q t ^ (s * (51 * t)) := by rw [← hD]; omega
    have hcni : (c : Int) < ((Q t ^ (s * (51 * t)) : Nat) : Int) := by exact_mod_cast hcn
    push_cast at hcni
    dsimp only [t_step]; omega
  have hndvd : ¬ (Q t : Int) ^ (s * (51 * t)) ∣ t_step := by
    intro hdvd
    have hle := Int.le_of_dvd ht_pos hdvd
    omega
  obtain ⟨e, he_lt, he_dvd, he_ndvd⟩ := LeastColumn.first_failure (Q t : Int) t_step (s * (51 * t)) hndvd
  have hs_pos : 0 < s := by unfold s; decide
  let b0 := e / s
  let idx := e % s
  have hb0_lt : b0 < 51 * t := by
    dsimp only [b0]; exact Nat.div_lt_of_lt_mul he_lt
  have hidx_lt : idx < s := Nat.mod_lt e hs_pos
  have he_eq : b0 * s + idx = e := by
    dsimp only [b0, idx]; rw [Nat.mul_comm]; exact Nat.div_add_mod e s
  -- Pivot block pays ≥ 2 / (Q t)^2!
  have hpivot : (2 : Rat) / (((Q t : Nat) : Rat) * ((Q t : Nat) : Rat)) ≤
      blockScoreVal t j b0 a + blockScoreVal t j b0 c - 2 * blockScoreVal t j b0 b := by
    obtain ⟨qa, hqa⟩ := hall_some a hfa b0 hb0_lt
    obtain ⟨qb, hqb⟩ := hall_some b hfb b0 hb0_lt
    obtain ⟨qc, hqc⟩ := hall_some c hfc b0 hb0_lt
    unfold blockScoreVal; rw [hqa, hqb, hqc]; simp only [optScore, blockScore]
    have h1I : InStateI (1 : Rat) := by unfold InStateI; grind
    have h1c : Close3 (1 : Rat) 1 1 (10 / (J0 : Rat)) := by
      have := invJ0_pos; exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
    have h1ss : s ≥ 4 → SameSidePStar (1 : Rat) 1 1 := fun _ => Or.inr (by unfold p_star; grind)
    have hAP : IsAP (blockInput t j b0 a) (blockInput t j b0 b) (blockInput t j b0 c) := by
      intro r; refine ⟨0, ?_⟩; unfold blockInput
      have hapr : (a : Rat) + (c : Rat) - 2 * (b : Rat) = 0 := by
        have : (a : Rat) + (c : Rat) = 2 * (b : Rat) := by exact_mod_cast hap
        grind
      grind
    have hca : (c : Int) - (a : Int) = 2 * t_step := by dsimp only [t_step]; omega
    have hmod : ModIntEq (blockInput t j b0 a) (blockInput t j b0 c) idx := by
      intro k hk
      have hle : b0 * s + k + 1 ≤ e := by omega
      have hd := LeastColumn.earlier he_dvd hle
      obtain ⟨m, hm⟩ := hd
      refine ⟨2 * m, ?_⟩
      unfold blockInput
      have hQpow_pos : (0 : Rat) < ((Q t ^ (b0 * s + k + 1) : Nat) : Rat) := by
        exact_mod_cast Nat.pow_pos (by omega : 0 < Q t)
      have hne : ((Q t ^ (b0 * s + k + 1) : Nat) : Rat) ≠ 0 := by grind
      have hca_r : (c : Rat) - (a : Rat) = ((2 * m : Int) : Rat) * ((Q t ^ (b0 * s + k + 1) : Nat) : Rat) := by
        have h1 : (c : Int) - (a : Int) = (2 * m) * ((Q t ^ (b0 * s + k + 1) : Nat) : Int) := by
          push_cast; rw [hca, hm]; grind
        have h2 : (((c : Int) - (a : Int) : Int) : Rat) =
            (((2 * m) * ((Q t ^ (b0 * s + k + 1) : Nat) : Int) : Int) : Rat) := by exact_mod_cast h1
        rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast, Rat.intCast_natCast] at h2
        exact h2
      push_cast at hca_r ⊢
      grind
    have hgap : HasOddGap (blockInput t j b0 c idx - blockInput t j b0 a idx) (Q t) := by
      intro k_pow m
      have hog := OddTransfer.oddGap hQ1i hQodd he_dvd he_ndvd k_pow m
      have hQepos : (0 : Rat) < ((Q t ^ (e + 1) : Nat) : Rat) := by
        exact_mod_cast Nat.pow_pos (by omega : 0 < Q t)
      have hQne : ((Q t : Nat) : Rat) ≠ 0 := by
        have : (0 : Rat) < ((Q t : Nat) : Rat) := by exact_mod_cast (by omega : 0 < Q t)
        grind
      have hQpne : ((Q t ^ (e + 1) : Nat) : Rat) ≠ 0 := by grind
      have hdiv_eq : ((Q t ^ e : Nat) : Rat) / ((Q t ^ (e + 1) : Nat) : Rat) = 1 / ((Q t : Nat) : Rat) := by
        rw [Nat.pow_succ]; push_cast; grind
      have hdiff_eq : (2 : Rat) ^ k_pow * (blockInput t j b0 c idx - blockInput t j b0 a idx) - (m : Rat) =
          (((2 ^ (k_pow + 1) * t_step - m * (Q t : Int) ^ (e + 1)) : Int) : Rat) / ((Q t ^ (e + 1) : Nat) : Rat) := by
        unfold blockInput
        rw [he_eq]
        have hnum : (2 : Rat) ^ k_pow * ((c : Rat) - (a : Rat)) - (m : Rat) * ((Q t ^ (e + 1) : Nat) : Rat) =
            (((2 ^ (k_pow + 1) * t_step - m * (Q t : Int) ^ (e + 1)) : Int) : Rat) := by
          have h1 : (c : Rat) - (a : Rat) = 2 * (t_step : Rat) := by
            have : ((c : Int) - (a : Int) : Rat) = ((2 * t_step : Int) : Rat) := by exact_mod_cast hca
            push_cast at this; exact this
          rw [h1, Int.pow_succ]; push_cast; rw [Rat.pow_succ]; grind
        grind
      rw [hdiff_eq]
      let V : Int := 2 ^ (k_pow + 1) * t_step - m * (Q t : Int) ^ (e + 1)
      have hogV : (Q t : Int) ^ e ≤ (V.natAbs : Int) := hog
      by_cases hV : 0 ≤ V
      · left
        have hVeq : (V.natAbs : Int) = V := by omega
        rw [hVeq] at hogV
        have hr : ((Q t ^ e : Nat) : Rat) ≤ (V : Rat) := by
          have h1 : ((Q t ^ e : Nat) : Int) ≤ V := by push_cast; exact hogV
          have h2 : (((Q t ^ e : Nat) : Int) : Rat) ≤ (V : Rat) := by exact_mod_cast h1
          rw [Rat.intCast_natCast] at h2; exact h2
        have hdiv := Rat.mul_le_mul_of_nonneg_right hr (by
          apply Classical.byContradiction; intro hn
          have hlt : 1 / ((Q t ^ (e + 1) : Nat) : Rat) < 0 := by grind
          have := Rat.mul_lt_mul_of_pos_right hlt hQepos; grind :
          (0 : Rat) ≤ 1 / ((Q t ^ (e + 1) : Nat) : Rat))
        grind
      · right
        have hVeq : (V.natAbs : Int) = -V := by omega
        rw [hVeq] at hogV
        have hr : ((Q t ^ e : Nat) : Rat) ≤ -(V : Rat) := by
          have h1 : ((Q t ^ e : Nat) : Int) ≤ -V := by push_cast; exact hogV
          have h2 : (((Q t ^ e : Nat) : Int) : Rat) ≤ ((-V : Int) : Rat) := by exact_mod_cast h1
          rw [Rat.intCast_natCast, Rat.intCast_neg] at h2; exact h2
        have hdiv := Rat.mul_le_mul_of_nonneg_right hr (by
          apply Classical.byContradiction; intro hn
          have hlt : 1 / ((Q t ^ (e + 1) : Nat) : Rat) < 0 := by grind
          have := Rat.mul_lt_mul_of_pos_right hlt hQepos; grind :
          (0 : Rat) ≤ 1 / ((Q t ^ (e + 1) : Nat) : Rat))
        grind
    exact runBlock_pivot_pays s (Q t) idx (by omega) hidx_lt 1 1 _ _ _ qa qb qc 0 0 0
      h1I h1I h1c h1ss hAP hmod hgap (by grind) hqa hqb hqc
  -- Sum over all 51*t blocks!
  have hsum : (2 : Rat) / (((Q t : Nat) : Rat) * ((Q t : Nat) : Rat)) ≤
      totalScore t j a + totalScore t j c - 2 * totalScore t j b :=
    rtotal_defect_ge _ _ _ (51 * t) b0 _ hb0_lt hblock_nn hpivot
  -- Multiply by 4 * Q^2 ≥ 8 ≥ 3, then floor_defect_ge_two!
  unfold C4cHeight.largeDefect familyH
  have hQ2_pos : (0 : Rat) < ((Q t ^ 2 : Nat) : Rat) := by
    exact_mod_cast Nat.pow_pos (by omega : 0 < Q t)
  have hQ2_eq : ((Q t ^ 2 : Nat) : Rat) = ((Q t : Nat) : Rat) * ((Q t : Nat) : Rat) := by
    rw [Nat.pow_two]; push_cast; rfl
  have hne : ((Q t : Nat) : Rat) * ((Q t : Nat) : Rat) ≠ 0 := by grind
  have hscaled : (8 : Rat) ≤
      (4 * ((Q t ^ 2 : Nat) : Rat)) * totalScore t j a +
      (4 * ((Q t ^ 2 : Nat) : Rat)) * totalScore t j c -
      2 * ((4 * ((Q t ^ 2 : Nat) : Rat)) * totalScore t j b) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hsum (by grind : (0 : Rat) ≤ 4 * ((Q t ^ 2 : Nat) : Rat))
    rw [hQ2_eq] at hm ⊢
    grind
  have hfl := floor_defect_ge_two hscaled
  omega

end FoldPayPivot

#print axioms FoldPayPivot.family_pays
