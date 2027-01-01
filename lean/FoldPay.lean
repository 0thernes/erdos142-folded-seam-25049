module
public import FoldPayNeg
public import OddTransfer

@[expose] public section

/-! Complete payment proof for FoldChart.familyF / familyH:
    Part 1: stepOrd_sync_mono, enlarged_seam_sync_mono, enlarged_restr_sync_mono,
            runBlock_sync_mono. -/
namespace FoldPay
open IntervalCut FoldRat FoldChart FoldPayScore FoldPayNeg
open FoldScale (s B Q)

theorem invJ0_pos : (0 : Rat) < 1 / (J0 : Rat) := by
  have hJ : (0 : Rat) < (J0 : Rat) := by exact_mod_cast (by unfold J0; decide : 0 < J0)
  apply Classical.byContradiction; intro hn
  have hle : 1 / (J0 : Rat) ≤ 0 := by grind
  have hm := Rat.mul_le_mul_of_nonneg_right hle (by grind : (0 : Rat) ≤ (J0 : Rat))
  have hne : (J0 : Rat) ≠ 0 := by grind
  grind

theorem close3_of_zero_sep {q1 q2 q3 d : Rat}
    (h0 : q1 + q3 - 2 * q2 = 0)
    (hns : ¬ (d ≤ q1 - q3 ∨ d ≤ q3 - q1)) :
    Close3 q1 q2 q3 d := by
  have h1 : q1 - q3 < d := by grind
  have h2 : q3 - q1 < d := by grind
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

theorem seam_X_close3 {r1 r2 r3 u1 u2 u3 : Rat}
    (hr : Close3 r1 r2 r3 (1 / (J0 : Rat)))
    (hu : Close3 u1 u2 u3 (1 / (J0 : Rat))) :
    Close3 (max (m_floor (seamX0 r1 u1)) (m_floor (seamX1 u1)))
           (max (m_floor (seamX0 r2 u2)) (m_floor (seamX1 u2)))
           (max (m_floor (seamX0 r3 u3)) (m_floor (seamX1 u3)))
           (6 / (J0 : Rat)) := by
  have hJ := invJ0_pos
  have hpair : ∀ (ra rb ua ub : Rat),
      (-(1 / (J0 : Rat)) < ra - rb ∧ ra - rb < 1 / (J0 : Rat)) →
      (-(1 / (J0 : Rat)) < ua - ub ∧ ua - ub < 1 / (J0 : Rat)) →
      -(6 / (J0 : Rat)) < max (m_floor (seamX0 ra ua)) (m_floor (seamX1 ua)) -
        max (m_floor (seamX0 rb ub)) (m_floor (seamX1 ub)) ∧
      max (m_floor (seamX0 ra ua)) (m_floor (seamX1 ua)) -
        max (m_floor (seamX0 rb ub)) (m_floor (seamX1 ub)) < 6 / (J0 : Rat) := by
    intro ra rb ua ub hrr huu
    have hX0 : -(10 / (J0 : Rat)) < seamX0 ra ua - seamX0 rb ub ∧
        seamX0 ra ua - seamX0 rb ub < 10 / (J0 : Rat) := by
      unfold seamX0 seamXD a_c x0 b_c
      change -(10 / (J0 : Rat)) < (if -293 / 1000 + 2 * ua ≤ -109 / 3600 + ua + 2 * (19 / 16) * ra then _ else _) -
          (if -293 / 1000 + 2 * ub ≤ -109 / 3600 + ub + 2 * (19 / 16) * rb then _ else _) ∧ _
      split <;> split <;> grind
    have hX1 : -(10 / (J0 : Rat)) < seamX1 ua - seamX1 ub ∧
        seamX1 ua - seamX1 ub < 10 / (J0 : Rat) := by
      unfold seamX1 ap_c; grind
    have hm0 := m_floor_lip_pair (by grind : (0 : Rat) ≤ 10 / (J0 : Rat)) hX0
    have hm1 := m_floor_lip_pair (by grind : (0 : Rat) ≤ 10 / (J0 : Rat)) hX1
    have hle : 19 / 32 * (10 / (J0 : Rat)) ≤ 6 / (J0 : Rat) := by grind
    change -(6 / (J0 : Rat)) < (if m_floor (seamX0 ra ua) ≤ m_floor (seamX1 ua) then _ else _) -
        (if m_floor (seamX0 rb ub) ≤ m_floor (seamX1 ub) then _ else _) ∧ _
    split <;> split <;> grind
  exact ⟨hpair r1 r2 u1 u2 hr.1 hu.1, hpair r2 r3 u2 u3 hr.2.1 hu.2.1, hpair r1 r3 u1 u3 hr.2.2 hu.2.2⟩

theorem seam_Y_close3 {r1 r2 r3 u1 u2 u3 : Rat}
    (hr : Close3 r1 r2 r3 (1 / (J0 : Rat)))
    (hu : Close3 u1 u2 u3 (1 / (J0 : Rat))) :
    Close3 (seamY r1 u1) (seamY r2 u2) (seamY r3 u3) (10 / (J0 : Rat)) := by
  have hJ := invJ0_pos
  have hpair : ∀ (ra rb ua ub : Rat),
      (-(1 / (J0 : Rat)) < ra - rb ∧ ra - rb < 1 / (J0 : Rat)) →
      (-(1 / (J0 : Rat)) < ua - ub ∧ ua - ub < 1 / (J0 : Rat)) →
      -(10 / (J0 : Rat)) < seamY ra ua - seamY rb ub ∧
      seamY ra ua - seamY rb ub < 10 / (J0 : Rat) := by
    intro ra rb ua ub hrr huu
    unfold seamY seamYV seamC a_c ap_c c0 b_c
    change -(10 / (J0 : Rat)) < (if _ ≤ _ then _ else _) - (if _ ≤ _ then _ else _) ∧ _
    split <;> split <;> grind
  exact ⟨hpair r1 r2 u1 u2 hr.1 hu.1, hpair r2 r3 u2 u3 hr.2.1 hu.2.1, hpair r1 r3 u1 u3 hr.2.2 hu.2.2⟩

/-- Helper: stepOrd monotonicity of min 2 (a1 + a3 - 2*a2). -/
theorem stepOrd_sync_mono {n' : Nat} (hn : 1 ≤ n')
    {M1 M2 M3 C1 C2 C3 : Rat} {W1 W2 W3 : Nat → Rat}
    {checkRet : Bool} {qs1 qs2 qs3 : List Rat} {a1 a2 a3 : Rat}
    (hMge1 : -1 / 12 ≤ M1) (hMle1 : M1 ≤ 11 / 240) (hCle1 : C1 ≤ 3 / 4)
    (hMge2 : -1 / 12 ≤ M2) (hMle2 : M2 ≤ 11 / 240) (hCle2 : C2 ≤ 3 / 4)
    (hMge3 : -1 / 12 ≤ M3) (hMle3 : M3 ≤ 11 / 240) (hCle3 : C3 ≤ 3 / 4)
    (hM : Close3 M1 M2 M3 (6 / (J0 : Rat)))
    (hC2 : C2 ≤ M2 + 3 / 4)
    (hW : IsAP W1 W2 W3)
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hrec : ∀ p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3,
      InStateI p1 → InStateI p2 → InStateI p3 →
      Close3 p1 p2 p3 (10 / (J0 : Rat)) →
      (n' ≥ 4 → SameSidePStar p1 p2 p3) →
      IsAP V1 V2 V3 →
      0 ≤ b1 + b3 - 2 * b2 →
      runBlock n' p1 V1 = some t1 →
      runBlock n' p2 V2 = some t2 →
      runBlock n' p3 V3 = some t3 →
      min 2 (b1 + b3 - 2 * b2) ≤ blockScoreAux b1 t1 + blockScoreAux b3 t3 - 2 * blockScoreAux b2 t2)
    (hs1 : stepOrd M1 C1 W1 checkRet n' (runBlock n') = some qs1)
    (hs2 : stepOrd M2 C2 W2 checkRet n' (runBlock n') = some qs2)
    (hs3 : stepOrd M3 C3 W3 checkRet n' (runBlock n') = some qs3)
    (hcr : n' ≥ 4 → checkRet = true) :
    min 2 (a1 + a3 - 2 * a2) ≤ blockScoreAux a1 qs1 + blockScoreAux a3 qs3 - 2 * blockScoreAux a2 qs2 := by
  obtain ⟨hl1, hq1⟩ := stepOrd_ok hMge1 hMle1 hCle1 (fun z W' tl hz h => runBlock_ok n' z W' tl hz h) hs1
  obtain ⟨hl2, hq2⟩ := stepOrd_ok hMge2 hMle2 hCle2 (fun z W' tl hz h => runBlock_ok n' z W' tl hz h) hs2
  obtain ⟨hl3, hq3⟩ := stepOrd_ok hMge3 hMle3 hCle3 (fun z W' tl hz h => runBlock_ok n' z W' tl hz h) hs3
  by_cases hstop : 2 ≤ a1 + a3 - 2 * a2
  · have hm : min 2 (a1 + a3 - 2 * a2) = 2 := by
      change (if 2 ≤ a1 + a3 - 2 * a2 then 2 else _) = 2; simp [hstop]
    rw [hm]
    exact scoreAux_stopped qs1 qs2 qs3 a1 a2 a3 (by omega) (by omega) hq1 hq2 hq3 hstop
  · have hm_le : min 2 (a1 + a3 - 2 * a2) ≤ a1 + a3 - 2 * a2 := rat_min_le_right _ _
    have hm_le2 : min 2 (a1 + a3 - 2 * a2) ≤ 2 := rat_min_le_left _ _
    have hhead : ∀ (M C : Rat) (W : Nat → Rat) (qs : List Rat),
        stepOrd M C W checkRet n' (runBlock n') = some qs →
        ∃ tl, qs = liftFrom M (W 0) :: tl := by
      intro M C W qs hst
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
    obtain ⟨tl1, htl1⟩ := hhead M1 C1 W1 qs1 hs1
    obtain ⟨tl2, htl2⟩ := hhead M2 C2 W2 qs2 hs2
    obtain ⟨tl3, htl3⟩ := hhead M3 C3 W3 qs3 hs3
    have hq1_r : -1 / 8 < liftFrom M1 (W1 0) ∧ liftFrom M1 (W1 0) < 7 / 8 := hq1 _ (by rw [htl1]; simp)
    have hq2_r : -1 / 8 < liftFrom M2 (W2 0) ∧ liftFrom M2 (W2 0) < 7 / 8 := hq2 _ (by rw [htl2]; simp)
    have hq3_r : -1 / 8 < liftFrom M3 (W3 0) ∧ liftFrom M3 (W3 0) < 7 / 8 := hq3 _ (by rw [htl3]; simp)
    rcases ap_int_cases hq1_r hq2_r hq3_r (liftFrom_ap_int (hW 0)) with hneg | hzero | hpos
    · exact False.elim (neg_carry_ord hn hMge1 hMle1 hCle1 hMge2 hCle2 hMge3 hMle3 hCle3 hM hC2 hW hs1 hs2 hs3 hneg)
    · by_cases hsep : 1 / (J0 : Rat) ≤ liftFrom M1 (W1 0) - liftFrom M3 (W3 0) ∨
                      1 / (J0 : Rat) ≤ liftFrom M3 (W3 0) - liftFrom M1 (W1 0)
      · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
        have hstep := step_gap_pays ha hzero hsep
        have hres := scoreAux_stopped tl1 tl2 tl3 _ _ _
          (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
          (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
          (fun x hx => hq1 x (by rw [htl1]; simp [hx]))
          (fun x hx => hq2 x (by rw [htl2]; simp [hx]))
          (fun x hx => hq3 x (by rw [htl3]; simp [hx]))
          hstep
        exact Rat.le_trans hm_le2 hres
      · have hqc := close3_of_zero_sep hzero hsep
        have hJ := invJ0_lt_eta
        have hJp := invJ0_pos
        rw [htl1, htl2, htl3]; simp only [blockScoreAux]
        have hacc := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) hzero (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
        have hacc' : a1 + a3 - 2 * a2 ≤
            ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M1 (W1 0) + 1 / 8) * (liftFrom M1 (W1 0) + 1 / 8)) +
            ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M3 (W3 0) + 1 / 8) * (liftFrom M3 (W3 0) + 1 / 8)) -
            2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom M2 (W2 0) + 1 / 8) * (liftFrom M2 (W2 0) + 1 / 8)) := by grind
        apply Rat.le_trans (rat_le_min hm_le2 (Rat.le_trans hm_le hacc'))
        unfold stepOrd at hs1 hs2 hs3; dsimp only at hs1 hs2 hs3
        split at hs1
        · rename_i hc1; have hc1' := of_decide_eq_true hc1
          have hml1 := rat_min_le_left (M1 + 1 / 2) C1
          split at hs1
          · rename_i hret1
            cases hr1 : runBlock n' (ZL (liftFrom M1 (W1 0))) (tailL (ZL (liftFrom M1 (W1 0))) (shift1 W1)) with
            | none => rw [hr1] at hs1; simp at hs1
            | some r1 =>
              rw [hr1, htl1] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
              have htl1_eq : r1 = tl1 := hs1.2; subst htl1_eq
              split at hs2
              · rename_i hc2; split at hs2
                · rename_i hret2
                  cases hr2 : runBlock n' (ZL (liftFrom M2 (W2 0))) (tailL (ZL (liftFrom M2 (W2 0))) (shift1 W2)) with
                  | none => rw [hr2] at hs2; simp at hs2
                  | some r2 =>
                    rw [hr2, htl2] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                    have htl2_eq : r2 = tl2 := hs2.2; subst htl2_eq
                    split at hs3
                    · rename_i hc3; split at hs3
                      · rename_i hret3
                        cases hr3 : runBlock n' (ZL (liftFrom M3 (W3 0))) (tailL (ZL (liftFrom M3 (W3 0))) (shift1 W3)) with
                        | none => rw [hr3] at hs3; simp at hs3
                        | some r3 =>
                          rw [hr3, htl3] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                          have htl3_eq : r3 = tl3 := hs3.2; subst htl3_eq
                          obtain ⟨_, hz1⟩ := ord_L_range hMge1 hMle1 hCle1 hc1'
                          obtain ⟨_, hz2⟩ := ord_L_range hMge2 hMle2 hCle2 (of_decide_eq_true hc2)
                          obtain ⟨_, hz3⟩ := ord_L_range hMge3 hMle3 hCle3 (of_decide_eq_true hc3)
                          have hzc : Close3 (ZL (liftFrom M1 (W1 0))) (ZL (liftFrom M2 (W2 0))) (ZL (liftFrom M3 (W3 0))) (10 / (J0 : Rat)) := by
                            unfold Close3 ZL at *; grind
                          have hss : n' ≥ 4 → SameSidePStar (ZL (liftFrom M1 (W1 0))) (ZL (liftFrom M2 (W2 0))) (ZL (liftFrom M3 (W3 0))) := by
                            intro hn4; have hct := hcr hn4; subst hct
                            simp only [Bool.not_true, Bool.false_or, returnOk, hn4, ↓reduceIte] at hret1 hret2 hret3
                            exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                          exact hrec _ _ _ _ _ _ r1 r2 r3 _ _ _ hz1 hz2 hz3 hzc hss
                            (isAP_tailL hW (by unfold ZL; grind)) (Rat.le_trans ha hacc') hr1 hr2 hr3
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
              cases hr1 : runBlock n' (ZH (liftFrom M1 (W1 0))) (tailH (ZH (liftFrom M1 (W1 0))) (shift1 W1)) with
              | none => rw [hr1] at hs1; simp at hs1
              | some r1 =>
                rw [hr1, htl1] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
                have htl1_eq : r1 = tl1 := hs1.2; subst htl1_eq
                split at hs2
                · rename_i hc2; exfalso
                  have := (of_decide_eq_true hc2).2; have := rat_min_le_left (M2 + 1 / 2) C2
                  unfold Close3 at hM hqc; grind
                · split at hs2
                  · rename_i _ hc2; split at hs2
                    · rename_i hret2
                      cases hr2 : runBlock n' (ZH (liftFrom M2 (W2 0))) (tailH (ZH (liftFrom M2 (W2 0))) (shift1 W2)) with
                      | none => rw [hr2] at hs2; simp at hs2
                      | some r2 =>
                        rw [hr2, htl2] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
                        have htl2_eq : r2 = tl2 := hs2.2; subst htl2_eq
                        split at hs3
                        · rename_i hc3; exfalso
                          have := (of_decide_eq_true hc3).2; have := rat_min_le_left (M3 + 1 / 2) C3
                          unfold Close3 at hM hqc; grind
                        · split at hs3
                          · rename_i _ hc3; split at hs3
                            · rename_i hret3
                              cases hr3 : runBlock n' (ZH (liftFrom M3 (W3 0))) (tailH (ZH (liftFrom M3 (W3 0))) (shift1 W3)) with
                              | none => rw [hr3] at hs3; simp at hs3
                              | some r3 =>
                                rw [hr3, htl3] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                                have htl3_eq : r3 = tl3 := hs3.2; subst htl3_eq
                                obtain ⟨_, hz1⟩ := ord_H_range hMge1 hCle1 hc1'
                                obtain ⟨_, hz2⟩ := ord_H_range hMge2 hCle2 (of_decide_eq_true hc2)
                                obtain ⟨_, hz3⟩ := ord_H_range hMge3 hCle3 (of_decide_eq_true hc3)
                                have hzc : Close3 (ZH (liftFrom M1 (W1 0))) (ZH (liftFrom M2 (W2 0))) (ZH (liftFrom M3 (W3 0))) (10 / (J0 : Rat)) := by
                                  unfold Close3 ZH at *; grind
                                have hss : n' ≥ 4 → SameSidePStar (ZH (liftFrom M1 (W1 0))) (ZH (liftFrom M2 (W2 0))) (ZH (liftFrom M3 (W3 0))) := by
                                  intro hn4; have hct := hcr hn4; subst hct
                                  simp only [Bool.not_true, Bool.false_or, returnOk, hn4, ↓reduceIte] at hret1 hret2 hret3
                                  exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                exact hrec _ _ _ _ _ _ r1 r2 r3 _ _ _ hz1 hz2 hz3 hzc hss
                                  (isAP_tailH hW (by unfold ZH; grind)) (Rat.le_trans ha hacc') hr1 hr2 hr3
                            · simp at hs3
                          · simp at hs3
                    · simp at hs2
                  · simp at hs2
            · simp at hs1
          · simp at hs1
    · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
      have hstep := step_wrap_pays ha hq2_r hpos
      have hres := scoreAux_stopped tl1 tl2 tl3 _ _ _
        (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
        (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
        (fun x hx => hq1 x (by rw [htl1]; simp [hx]))
        (fun x hx => hq2 x (by rw [htl2]; simp [hx]))
        (fun x hx => hq3 x (by rw [htl3]; simp [hx]))
        hstep
      exact Rat.le_trans hm_le2 hres

/-- Enlarged-row lower bound helper. -/
theorem enlarged_q_lo {m : Nat} {p : Rat} {W : Nat → Rat} {qs : List Rat}
    (hp : p_star ≤ p) (hr : runBlock (m + 4) p W = some qs) :
    -d1 + eta < liftFrom (-d1) (W 0) := by
  unfold runBlock at hr; dsimp only at hr
  rw [decide_eq_false (by grind : ¬ (p < p_star))] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · rename_i hc; exact (of_decide_eq_true hc).1
  · split at hr
    · rename_i _ hc; have := (of_decide_eq_true hc).1; unfold d1 eta at *; grind
    · split at hr
      · rename_i _ _ hc; have := (of_decide_eq_true hc).1; unfold d1 eta at *; grind
      · split at hr
        · rename_i _ _ _ hc; have := (of_decide_eq_true hc).1; unfold d1 eta at *; grind
        · simp at hr

/-- Enlarged-row negative carry (q1 + q3 - 2*q2 = -1) is impossible. -/
theorem neg_carry_enlarged {m : Nat} {p1 p2 p3 : Rat} {W1 W2 W3 : Nat → Rat}
    {qs1 qs2 qs3 : List Rat}
    (hp1 : p_star ≤ p1) (hp2 : p_star ≤ p2) (hp3 : p_star ≤ p3)
    (hW : IsAP W1 W2 W3)
    (hr1 : runBlock (m + 4) p1 W1 = some qs1)
    (hr2 : runBlock (m + 4) p2 W2 = some qs2)
    (hr3 : runBlock (m + 4) p3 W3 = some qs3)
    (hneg : liftFrom (-d1) (W1 0) + liftFrom (-d1) (W3 0) - 2 * liftFrom (-d1) (W2 0) = -1) :
    False := by
  have hq1_lo := enlarged_q_lo hp1 hr1
  have hq3_lo := enlarged_q_lo hp3 hr3
  unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
  rw [decide_eq_false (by grind : ¬ (p1 < p_star))] at hr1
  rw [decide_eq_false (by grind : ¬ (p2 < p_star))] at hr2
  rw [decide_eq_false (by grind : ¬ (p3 < p_star))] at hr3
  simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3
  split at hr2
  · rename_i hc2; have := (of_decide_eq_true hc2).2; unfold d1 eta at *; grind
  · split at hr2
    · rename_i _ hc2; have hc2' := of_decide_eq_true hc2
      have hq1_hi : liftFrom (-d1) (W1 0) < 486 / 1000 - eta := by unfold d1 eta at *; grind
      have hq3_hi : liftFrom (-d1) (W3 0) < 486 / 1000 - eta := by unfold d1 eta at *; grind
      rw [decide_eq_true ⟨hq1_lo, hq1_hi⟩] at hr1; simp only [↓reduceIte] at hr1
      rw [decide_eq_true ⟨hq3_lo, hq3_hi⟩] at hr3; simp only [↓reduceIte] at hr3
      split at hr1
      · cases h1 : runBlock (m + 3) _ _ with
        | none => rw [h1] at hr1; simp at hr1
        | some t1 =>
          split at hr3
          · cases h3 : runBlock (m + 3) _ _ with
            | none => rw [h3] at hr3; simp at hr3
            | some t3 =>
              exact neg_carry_seam_mid hW ⟨hq1_lo, hq1_hi⟩ ⟨hq3_lo, hq3_hi⟩ hc2' hneg h1 h3 hr2
          · simp at hr3
      · simp at hr1
    · split at hr2
      · rename_i _ _ hc2; have hc2' := of_decide_eq_true hc2
        have hq1_hi : liftFrom (-d1) (W1 0) < 486 / 1000 - eta := by unfold d1 eta at *; grind
        have hq3_hi : liftFrom (-d1) (W3 0) < 486 / 1000 - eta := by unfold d1 eta at *; grind
        rw [decide_eq_true ⟨hq1_lo, hq1_hi⟩] at hr1; simp only [↓reduceIte] at hr1
        rw [decide_eq_true ⟨hq3_lo, hq3_hi⟩] at hr3; simp only [↓reduceIte] at hr3
        split at hr1
        · cases h1 : runBlock (m + 3) _ _ with
          | none => rw [h1] at hr1; simp at hr1
          | some t1 =>
            split at hr3
            · cases h3 : runBlock (m + 3) _ _ with
              | none => rw [h3] at hr3; simp at hr3
              | some t3 =>
                split at hr2
                · cases h2 : runBlock (m + 3) _ _ with
                  | none => rw [h2] at hr2; simp at hr2
                  | some t2 =>
                    obtain ⟨_, hz1⟩ := directL_range ⟨hq1_lo, hq1_hi⟩
                    obtain ⟨_, hz3⟩ := directL_range ⟨hq3_lo, hq3_hi⟩
                    obtain ⟨_, hz2⟩ := ordH_enlarged_range hc2'
                    have hz : ZL (liftFrom (-d1) (W1 0)) + ZL (liftFrom (-d1) (W3 0)) + ZH (liftFrom (-d1) (W2 0)) = 0 := by
                      unfold ZL ZH; grind
                    exact signed_obstruction (m + 3) (by omega) _ _ _ _ _ _ t1 t3 t2
                      hz1 hz3 hz2 (by grind) (modHalfSum_LLH (m + 3) hW hz) h1 h3 h2
                · simp at hr2
            · simp at hr3
        · simp at hr1
      · split at hr2
        · rename_i _ _ _ hc2; have hc2' := of_decide_eq_true hc2
          split at hr2
          · rename_i ht2_c; split at hr2
            · cases h2 : runBlock (m + 2) _ _ with
              | none => rw [h2] at hr2; simp at hr2
              | some t2 =>
                split at hr1
                · rename_i hc1; split at hr1
                  · cases h1 : runBlock (m + 3) _ _ with
                    | none => rw [h1] at hr1; simp at hr1
                    | some t1 =>
                      split at hr3
                      · rename_i hc3; split at hr3
                        · cases h3 : runBlock (m + 3) _ _ with
                          | none => rw [h3] at hr3; simp at hr3
                          | some t3 =>
                            exact neg_carry_restr_dd hW (of_decide_eq_true hc1) (of_decide_eq_true hc3)
                              hc2' hneg h1 h3 (of_decide_eq_true ht2_c) h2
                        · simp at hr3
                      · split at hr3
                        · rename_i _ hc3
                          exact neg_carry_seam_end hW (of_decide_eq_true hc1) (of_decide_eq_true hc3)
                            hc2' hneg h1 (of_decide_eq_true ht2_c) h2 hr3
                        · split at hr3
                          · rename_i _ _ hc3; exfalso; have := (of_decide_eq_true hc3).1; unfold d1 eta at *; grind
                          · split at hr3
                            · rename_i _ _ _ hc3; exfalso; have := (of_decide_eq_true hc3).1; unfold d1 eta at *; grind
                            · simp at hr3
                  · simp at hr1
                · split at hr1
                  · rename_i _ hc1; have hc1' := of_decide_eq_true hc1
                    have hq3_hi : liftFrom (-d1) (W3 0) < 486 / 1000 - eta := by unfold d1 eta at *; grind
                    rw [decide_eq_true ⟨hq3_lo, hq3_hi⟩] at hr3; simp only [↓reduceIte] at hr3
                    split at hr3
                    · cases h3 : runBlock (m + 3) _ _ with
                      | none => rw [h3] at hr3; simp at hr3
                      | some t3 =>
                        have hW_sym : IsAP W3 W2 W1 := fun i => by
                          obtain ⟨k, hk⟩ := hW i; exact ⟨k, by grind⟩
                        exact neg_carry_seam_end hW_sym ⟨hq3_lo, hq3_hi⟩ hc1' hc2' (by grind) h3
                          (of_decide_eq_true ht2_c) h2 hr1
                    · simp at hr3
                  · split at hr1
                    · rename_i _ _ hc1; exfalso; have := (of_decide_eq_true hc1).1; unfold d1 eta at *; grind
                    · split at hr1
                      · rename_i _ _ _ hc1; exfalso; have := (of_decide_eq_true hc1).1; unfold d1 eta at *; grind
                      · simp at hr1
            · simp at hr2
          · simp at hr2
        · simp at hr2

/-- Standalone helper for the Seam branch of enlarged synchronized step. -/
theorem enlarged_seam_sync_mono {m : Nat} {q1 q2 q3 : Rat} {W1 W2 W3 : Nat → Rat}
    {tl1 tl2 tl3 : List Rat} {a1 a2 a3 : Rat}
    (hc1 : 486 / 1000 + eta < q1 ∧ q1 < 522 / 1000 - eta)
    (hc2 : 486 / 1000 + eta < q2 ∧ q2 < 522 / 1000 - eta)
    (hc3 : 486 / 1000 + eta < q3 ∧ q3 < 522 / 1000 - eta)
    (hzero : q1 + q3 - 2 * q2 = 0)
    (hqc : Close3 q1 q2 q3 (1 / (J0 : Rat)))
    (hW : IsAP W1 W2 W3)
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hl1 : tl1.length = m + 3) (hl2 : tl2.length = m + 3) (hl3 : tl3.length = m + 3)
    (htl1 : ∀ x ∈ tl1, -1 / 8 < x ∧ x < 7 / 8)
    (htl2 : ∀ x ∈ tl2, -1 / 8 < x ∧ x < 7 / 8)
    (htl3 : ∀ x ∈ tl3, -1 / 8 < x ∧ x < 7 / 8)
    (hrec : ∀ p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3,
      InStateI p1 → InStateI p2 → InStateI p3 →
      Close3 p1 p2 p3 (10 / (J0 : Rat)) →
      (m + 1 ≥ 4 → SameSidePStar p1 p2 p3) →
      IsAP V1 V2 V3 →
      0 ≤ b1 + b3 - 2 * b2 →
      runBlock (m + 1) p1 V1 = some t1 →
      runBlock (m + 1) p2 V2 = some t2 →
      runBlock (m + 1) p3 V3 = some t3 →
      min 2 (b1 + b3 - 2 * b2) ≤ blockScoreAux b1 t1 + blockScoreAux b3 t3 - 2 * blockScoreAux b2 t2)
    (hs1 :
      let r := q1 - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if isSheetZero r (W1 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W1) true (m + 1) (runBlock (m + 1))).map (fun tl => q1 :: u :: tl)
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) then
        if (if isSheetZero r (W1 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W1) true (m + 1) (runBlock (m + 1))).map (fun tl => q1 :: u :: tl)
        else none
      else none) = some (q1 :: tl1))
    (hs2 :
      let r := q2 - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if isSheetZero r (W2 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W2) true (m + 1) (runBlock (m + 1))).map (fun tl => q2 :: u :: tl)
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) then
        if (if isSheetZero r (W2 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W2) true (m + 1) (runBlock (m + 1))).map (fun tl => q2 :: u :: tl)
        else none
      else none) = some (q2 :: tl2))
    (hs3 :
      let r := q3 - 1 / 2
      let u := liftFrom 0 (seamC r - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
      (if decide (eta < u ∧ u < seamL r - eta) then
        (stepOrd (max (m_floor (seamX0 r u)) (m_floor (seamX1 u)))
          (if isSheetZero r (W3 1) u then C_cap (seamX0 r u) else C_cap (seamX1 u))
          (tailLowFold r (seamXD r u) W3) true (m + 1) (runBlock (m + 1))).map (fun tl => q3 :: u :: tl)
      else if decide (seamL r + eta < u ∧ u < seamU r - eta) then
        if (if isSheetZero r (W3 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) then
          (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
            (tailHighFold r (seamYV r u) W3) true (m + 1) (runBlock (m + 1))).map (fun tl => q3 :: u :: tl)
        else none
      else none) = some (q3 :: tl3)) :
    min 2 (a1 + a3 - 2 * a2) ≤ blockScoreAux a1 tl1 + blockScoreAux a3 tl3 - 2 * blockScoreAux a2 tl2 := by
  dsimp only at hs1 hs2 hs3
  have hJ := invJ0_lt_eta
  have hJp := invJ0_pos
  have hr_ap : (q1 - 1 / 2) + (q3 - 1 / 2) - 2 * (q2 - 1 / 2) = 0 := by grind
  have hrc : Close3 (q1 - 1 / 2) (q2 - 1 / 2) (q3 - 1 / 2) (1 / (J0 : Rat)) := by
    unfold Close3 at *; grind
  have hu_ap_in : ∃ k : Int,
      (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) +
      (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) -
      2 * (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) = (k : Rat) := by
    obtain ⟨kw, hkw⟩ := hW 1
    refine ⟨2 * kw, ?_⟩
    unfold seamC; push_cast; grind
  have hheadS : ∀ (q : Rat) (W : Nat → Rat) (tl : List Rat),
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
    intro q W tl r u hs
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
  obtain ⟨s1, hs1_eq⟩ := hheadS q1 W1 tl1 hs1
  obtain ⟨s2, hs2_eq⟩ := hheadS q2 W2 tl2 hs2
  obtain ⟨s3, hs3_eq⟩ := hheadS q3 W3 tl3 hs3
  have hu1_r : -1 / 8 < liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) ∧
      liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) < 7 / 8 := htl1 _ (by rw [hs1_eq]; simp)
  have hu2_r : -1 / 8 < liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) ∧
      liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) < 7 / 8 := htl2 _ (by rw [hs2_eq]; simp)
  have hu3_r : -1 / 8 < liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) ∧
      liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) < 7 / 8 := htl3 _ (by rw [hs3_eq]; simp)
  rcases ap_int_cases hu1_r hu2_r hu3_r (liftFrom_ap_int hu_ap_in) with huneg | huzero | hupos
  · -- Negative angular carry
    exfalso
    have hL_close : -(3 / (J0 : Rat)) < seamL (q1 - 1 / 2) - seamL (q2 - 1 / 2) ∧
        seamL (q1 - 1 / 2) - seamL (q2 - 1 / 2) < 3 / (J0 : Rat) ∧
        -(3 / (J0 : Rat)) < seamL (q3 - 1 / 2) - seamL (q2 - 1 / 2) ∧
        seamL (q3 - 1 / 2) - seamL (q2 - 1 / 2) < 3 / (J0 : Rat) := by
      unfold seamL b_c g_c; unfold Close3 at hrc; grind
    have hL1_pos : 39 / 100 < seamL (q1 - 1 / 2) := by unfold seamL L0 b_c g_c eta at *; grind
    have hL2_pos : 39 / 100 < seamL (q2 - 1 / 2) := by unfold seamL L0 b_c g_c eta at *; grind
    have hL3_pos : 39 / 100 < seamL (q3 - 1 / 2) := by unfold seamL L0 b_c g_c eta at *; grind
    have hL2_lt1 : seamL (q2 - 1 / 2) < 1 / 2 := by unfold seamL L0 b_c g_c eta at *; grind
    have hu1_gt : eta < liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) := by
      split at hs1
      · rename_i hc; exact (of_decide_eq_true hc).1
      · split at hs1
        · rename_i _ hc; have := (of_decide_eq_true hc).1; grind
        · simp at hs1
    have hu3_gt : eta < liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) := by
      split at hs3
      · rename_i hc; exact (of_decide_eq_true hc).1
      · split at hs3
        · rename_i _ hc; have := (of_decide_eq_true hc).1; grind
        · simp at hs3
    have hu2_lt : liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) < seamU (q2 - 1 / 2) - eta := by
      split at hs2
      · rename_i hc; have := (of_decide_eq_true hc).2; unfold seamU; grind
      · split at hs2
        · rename_i _ hc; exact (of_decide_eq_true hc).2
        · simp at hs2
    have hu1_low : eta < liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) ∧
        liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) < seamL (q1 - 1 / 2) - eta := by
      unfold seamU at hu2_lt; grind
    have hu3_low : eta < liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) ∧
        liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) < seamL (q3 - 1 / 2) - eta := by
      unfold seamU at hu2_lt; grind
    have hu2_high : seamL (q2 - 1 / 2) + eta < liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) ∧
        liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) < seamU (q2 - 1 / 2) - eta := by
      unfold seamU at *; grind
    rw [decide_eq_true hu1_low] at hs1; simp only [↓reduceIte] at hs1
    rw [decide_eq_true hu3_low] at hs3; simp only [↓reduceIte] at hs3
    have hnotL2 : ¬ (eta < liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) ∧
        liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) < seamL (q2 - 1 / 2) - eta) := by
      unfold eta; grind
    rw [decide_eq_false hnotL2] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    rw [decide_eq_true hu2_high] at hs2; simp only [↓reduceIte] at hs2
    cases hst1 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
    | none => rw [hst1] at hs1; simp at hs1
    | some t1 =>
      cases hst3 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
      | none => rw [hst3] at hs3; simp at hs3
      | some t3 =>
        have hst2_ex : ∃ t2, stepOrd (m_floor (seamY (q2 - 1 / 2) (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))))))
            (C_cap (seamY (q2 - 1 / 2) (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))))))
            (tailHighFold (q2 - 1 / 2) (seamYV (q2 - 1 / 2) (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))))) W2)
            true (m + 1) (runBlock (m + 1)) = some t2 := by
          cases hst2 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
          | none => rw [hst2] at hs2; simp at hs2
          | some t2 => exact ⟨t2, rfl⟩
        obtain ⟨t2, hst2⟩ := hst2_ex
        exact neg_carry_angular hc1 hc2 hc3 hr_ap hW hu1_low hu3_low hu2_high huneg hst1 hst3 hst2
  · -- Zero angular defect
    by_cases husep : 1 / (J0 : Rat) ≤
        liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) -
        liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) ∨
        1 / (J0 : Rat) ≤
        liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) -
        liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2))))
    · rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
      have hstep := step_gap_pays ha huzero husep
      have hres := scoreAux_stopped s1 s2 s3 _ _ _
        (by rw [hs1_eq] at hl1; rw [hs2_eq] at hl2; simp at hl1 hl2; omega)
        (by rw [hs3_eq] at hl3; rw [hs2_eq] at hl2; simp at hl3 hl2; omega)
        (fun x hx => htl1 x (by rw [hs1_eq]; simp [hx]))
        (fun x hx => htl2 x (by rw [hs2_eq]; simp [hx]))
        (fun x hx => htl3 x (by rw [hs3_eq]; simp [hx]))
        hstep
      exact Rat.le_trans (rat_min_le_left _ _) hres
    · have huc := close3_of_zero_sep huzero husep
      rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
      have hacc2 := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) huzero (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
      have ha'' : a1 + a3 - 2 * a2 ≤
          ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) *
            (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) + 1 / 8) *
            (liftFrom 0 (seamC (q1 - 1 / 2) - (-2 * W1 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q1 - 1 / 2)))) + 1 / 8)) +
          ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) *
            (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) + 1 / 8) *
            (liftFrom 0 (seamC (q3 - 1 / 2) - (-2 * W3 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q3 - 1 / 2)))) + 1 / 8)) -
          2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) *
            (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) + 1 / 8) *
            (liftFrom 0 (seamC (q2 - 1 / 2) - (-2 * W2 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (q2 - 1 / 2)))) + 1 / 8)) := by grind
      apply Rat.le_trans (rat_le_min (rat_min_le_left _ _) (Rat.le_trans (rat_min_le_right _ _) ha''))
      have hL_close : Close3 (seamL (q1 - 1 / 2)) (seamL (q2 - 1 / 2)) (seamL (q3 - 1 / 2)) (3 / (J0 : Rat)) := by
        unfold seamL b_c g_c; unfold Close3 at hrc; exact ⟨by grind, by grind, by grind⟩
      split at hs1
      · rename_i hu1c
        cases hst1 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
        | none => rw [hst1] at hs1; simp at hs1
        | some t1 =>
          rw [hst1, hs1_eq] at hs1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs1
          have heq1 : t1 = s1 := hs1.2.2; subst heq1
          split at hs2
          · rename_i hu2c
            cases hst2 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
            | none => rw [hst2] at hs2; simp at hs2
            | some t2 =>
              rw [hst2, hs2_eq] at hs2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs2
              have heq2 : t2 = s2 := hs2.2.2; subst heq2
              split at hs3
              · rename_i hu3c
                cases hst3 : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
                | none => rw [hst3] at hs3; simp at hs3
                | some t3 =>
                  rw [hst3, hs3_eq] at hs3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hs3
                  have heq3 : t3 = s3 := hs3.2.2; subst heq3
                  obtain ⟨_, _, hM1ge, hM1le⟩ := seam_low_range hc1 (of_decide_eq_true hu1c)
                  obtain ⟨_, _, hM2ge, hM2le⟩ := seam_low_range hc2 (of_decide_eq_true hu2c)
                  obtain ⟨_, _, hM3ge, hM3le⟩ := seam_low_range hc3 (of_decide_eq_true hu3c)
                  have hC_le : ∀ (sh : Bool) (r u : Rat),
                      (if sh then C_cap (seamX0 r u) else C_cap (seamX1 u)) ≤ 3 / 4 := by
                    intro sh r u; split <;> exact C_cap_le _
                  have hC2_add : ∀ (sh : Bool) (r u : Rat),
                      (if sh then C_cap (seamX0 r u) else C_cap (seamX1 u)) ≤
                      max (m_floor (seamX0 r u)) (m_floor (seamX1 u)) + 3 / 4 := by
                    intro sh r u; split
                    · exact Rat.le_trans (C_cap_le_m_floor_add _) (by have := rat_le_max_left (m_floor (seamX0 r u)) (m_floor (seamX1 u)); grind)
                    · exact Rat.le_trans (C_cap_le_m_floor_add _) (by have := rat_le_max_right (m_floor (seamX0 r u)) (m_floor (seamX1 u)); grind)
                  exact stepOrd_sync_mono (by omega)
                    hM1ge hM1le (hC_le _ _ _) hM2ge hM2le (hC_le _ _ _) hM3ge hM3le (hC_le _ _ _)
                    (seam_X_close3 hrc huc) (hC2_add _ _ _)
                    (isAP_tailLowFold hW hr_ap huzero) (Rat.le_trans ha ha'')
                    hrec hst1 hst2 hst3 (fun _ => rfl)
              · split at hs3
                · rename_i _ hu3c; exfalso; have := (of_decide_eq_true hu3c).1; have := (of_decide_eq_true hu1c).2; unfold Close3 at huc hL_close; grind
                · simp at hs3
          · split at hs2
            · rename_i _ hu2c; exfalso; have := (of_decide_eq_true hu2c).1; have := (of_decide_eq_true hu1c).2; unfold Close3 at huc hL_close; grind
            · simp at hs2
      · split at hs1
        · rename_i _ hu1c
          have hst_ex : ∀ (q : Rat) (W : Nat → Rat) (s : List Rat),
              let r := q - 1 / 2
              let u := liftFrom 0 (seamC r - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * r)))
              (if (if isSheetZero r (W 1) u then decide (u < P_star - eta ∨ P_star + eta < u) else decide (u < P_star - eta)) = true then
                Option.map (fun tl => q :: u :: tl)
                  (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                    (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)))
              else none) = some (q :: u :: s) →
              stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)) = some s := by
            intro q W s r u hs
            cases h : stepOrd (m_floor (seamY r u)) (C_cap (seamY r u))
                (tailHighFold r (seamYV r u) W) true (m + 1) (runBlock (m + 1)) with
            | none => rw [h] at hs; simp at hs
            | some t =>
              rw [h] at hs; simp only [Option.map_some] at hs
              split at hs <;> (simp at hs; rw [hs.2])
          rw [hs1_eq] at hs1; have hst1 := hst_ex q1 W1 s1 hs1
          split at hs2
          · rename_i hu2c; exfalso; have := (of_decide_eq_true hu2c).2; have := (of_decide_eq_true hu1c).1; unfold Close3 at huc hL_close; grind
          · split at hs2
            · rename_i _ hu2c; rw [hs2_eq] at hs2; have hst2 := hst_ex q2 W2 s2 hs2
              split at hs3
              · rename_i hu3c; exfalso; have := (of_decide_eq_true hu3c).2; have := (of_decide_eq_true hu1c).1; unfold Close3 at huc hL_close; grind
              · split at hs3
                · rename_i _ hu3c; rw [hs3_eq] at hs3; have hst3 := hst_ex q3 W3 s3 hs3
                  obtain ⟨_, _, hYI1⟩ := seam_high_range hc1 (of_decide_eq_true hu1c)
                  obtain ⟨_, _, hYI2⟩ := seam_high_range hc2 (of_decide_eq_true hu2c)
                  obtain ⟨_, _, hYI3⟩ := seam_high_range hc3 (of_decide_eq_true hu3c)
                  exact stepOrd_sync_mono (by omega)
                    (m_floor_ge hYI1) (m_floor_le hYI1) (C_cap_le _)
                    (m_floor_ge hYI2) (m_floor_le hYI2) (C_cap_le _)
                    (m_floor_ge hYI3) (m_floor_le hYI3) (C_cap_le _)
                    (m_floor_close3 (seam_Y_close3 hrc huc)) (C_cap_le_m_floor_add _)
                    (isAP_tailHighFold hW hr_ap huzero) (Rat.le_trans ha ha'')
                    hrec hst1 hst2 hst3 (fun _ => rfl)
                · simp at hs3
            · simp at hs2
        · simp at hs1
  · -- Positive angular wrap
    rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
    have hstep := step_wrap_pays ha hu2_r hupos
    have hres := scoreAux_stopped s1 s2 s3 _ _ _
      (by rw [hs1_eq] at hl1; rw [hs2_eq] at hl2; simp at hl1 hl2; omega)
      (by rw [hs3_eq] at hl3; rw [hs2_eq] at hl2; simp at hl3 hl2; omega)
      (fun x hx => htl1 x (by rw [hs1_eq]; simp [hx]))
      (fun x hx => htl2 x (by rw [hs2_eq]; simp [hx]))
      (fun x hx => htl3 x (by rw [hs3_eq]; simp [hx]))
      hstep
    exact Rat.le_trans (rat_min_le_left _ _) hres

/-- Standalone helper for the Restricted branch of enlarged synchronized step. -/
theorem enlarged_restr_sync_mono {m : Nat} {q1 q2 q3 : Rat} {W1 W2 W3 : Nat → Rat}
    {tl1 tl2 tl3 : List Rat} {a1 a2 a3 : Rat}
    (hc1 : 736 / 1000 + eta < q1 ∧ q1 < 754 / 1000 - eta)
    (hc2 : 736 / 1000 + eta < q2 ∧ q2 < 754 / 1000 - eta)
    (hc3 : 736 / 1000 + eta < q3 ∧ q3 < 754 / 1000 - eta)
    (hzero : q1 + q3 - 2 * q2 = 0)
    (hW : IsAP W1 W2 W3)
    (ha : 0 ≤ a1 + a3 - 2 * a2)
    (hl1 : tl1.length = m + 3) (hl2 : tl2.length = m + 3) (hl3 : tl3.length = m + 3)
    (htl1 : ∀ x ∈ tl1, -1 / 8 < x ∧ x < 7 / 8)
    (htl2 : ∀ x ∈ tl2, -1 / 8 < x ∧ x < 7 / 8)
    (htl3 : ∀ x ∈ tl3, -1 / 8 < x ∧ x < 7 / 8)
    (hrec : ∀ p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3,
      InStateI p1 → InStateI p2 → InStateI p3 →
      Close3 p1 p2 p3 (10 / (J0 : Rat)) →
      (m + 2 ≥ 4 → SameSidePStar p1 p2 p3) →
      IsAP V1 V2 V3 →
      0 ≤ b1 + b3 - 2 * b2 →
      runBlock (m + 2) p1 V1 = some t1 →
      runBlock (m + 2) p2 V2 = some t2 →
      runBlock (m + 2) p3 V3 = some t3 →
      min 2 (b1 + b3 - 2 * b2) ≤ blockScoreAux b1 t1 + blockScoreAux b3 t3 - 2 * blockScoreAux b2 t2)
    (ht1c : j_c - 2 * g_c * (q1 - 3 / 4) + eta < liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0) ∧
            liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0) < H_c - 2 * b_c * (q1 - 3 / 4) - eta)
    (ht2c : j_c - 2 * g_c * (q2 - 3 / 4) + eta < liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0) ∧
            liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0) < H_c - 2 * b_c * (q2 - 3 / 4) - eta)
    (ht3c : j_c - 2 * g_c * (q3 - 3 / 4) + eta < liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) ∧
            liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) < H_c - 2 * b_c * (q3 - 3 / 4) - eta)
    (hret1 : returnOk (m + 2) (ZL (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0))) = true)
    (hret2 : returnOk (m + 2) (ZL (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0))) = true)
    (hret3 : returnOk (m + 2) (ZL (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0))) = true)
    (s1 s2 s3 : List Rat)
    (hs1_eq : tl1 = liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0) :: s1)
    (hs2_eq : tl2 = liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0) :: s2)
    (hs3_eq : tl3 = liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) :: s3)
    (h1 : runBlock (m + 2) (ZL (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0)))
            (tailL (ZL (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0))) (shift1 (tailH (ZH q1) (shift1 W1)))) = some s1)
    (h2 : runBlock (m + 2) (ZL (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0)))
            (tailL (ZL (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0))) (shift1 (tailH (ZH q2) (shift1 W2)))) = some s2)
    (h3 : runBlock (m + 2) (ZL (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0)))
            (tailL (ZL (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0))) (shift1 (tailH (ZH q3) (shift1 W3)))) = some s3) :
    min 2 (a1 + a3 - 2 * a2) ≤ blockScoreAux a1 tl1 + blockScoreAux a3 tl3 - 2 * blockScoreAux a2 tl2 := by
  have hJp := invJ0_pos
  rw [hs1_eq, hs2_eq, hs3_eq]; simp only [blockScoreAux]
  have hW_H := isAP_tailH (z1 := ZH q1) (z2 := ZH q2) (z3 := ZH q3) hW (by unfold ZH; grind)
  obtain ⟨kt, hkt⟩ := liftFrom_ap_int
    (lo1 := j_c - 2 * g_c * (q1 - 3 / 4))
    (lo2 := j_c - 2 * g_c * (q2 - 3 / 4))
    (lo3 := j_c - 2 * g_c * (q3 - 3 / 4)) (hW_H 0)
  have ht_lo : (-1 : Int) < kt := int_lt_of_rat_lt (by
    have : (-1 : Rat) < (kt : Rat) := by unfold j_c H_c g_c b_c eta at *; grind
    simpa using this)
  have ht_hi : kt < (1 : Int) := int_lt_of_rat_lt (by
    have : (kt : Rat) < (1 : Rat) := by unfold j_c H_c g_c b_c eta at *; grind
    simpa using this)
  have hkt0 : kt = 0 := by omega
  subst hkt0; simp at hkt
  by_cases htsep : 1 / (J0 : Rat) ≤
      liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0) -
      liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) ∨
      1 / (J0 : Rat) ≤
      liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) -
      liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0)
  · have hstep := step_gap_pays ha hkt htsep
    have hres := scoreAux_stopped s1 s2 s3 _ _ _
      (by rw [hs1_eq] at hl1; rw [hs2_eq] at hl2; simp at hl1 hl2; omega)
      (by rw [hs3_eq] at hl3; rw [hs2_eq] at hl2; simp at hl3 hl2; omega)
      (fun x hx => htl1 x (by rw [hs1_eq]; simp [hx]))
      (fun x hx => htl2 x (by rw [hs2_eq]; simp [hx]))
      (fun x hx => htl3 x (by rw [hs3_eq]; simp [hx]))
      hstep
    exact Rat.le_trans (rat_min_le_left _ _) hres
  · have htc := close3_of_zero_sep hkt htsep
    have hacc2 := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) hkt (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
    have ha'' : a1 + a3 - 2 * a2 ≤
        ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) *
          (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0) + 1 / 8) *
          (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0) + 1 / 8)) +
        ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) *
          (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) + 1 / 8) *
          (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0) + 1 / 8)) -
        2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) *
          (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0) + 1 / 8) *
          (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0) + 1 / 8)) := by grind
    apply Rat.le_trans (rat_le_min (rat_min_le_left _ _) (Rat.le_trans (rat_min_le_right _ _) ha''))
    obtain ⟨_, _, hz1⟩ := restricted_range hc1 ht1c
    obtain ⟨_, _, hz2⟩ := restricted_range hc2 ht2c
    obtain ⟨_, _, hz3⟩ := restricted_range hc3 ht3c
    have hzc : Close3 (ZL (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0)))
                      (ZL (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0)))
                      (ZL (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0))) (10 / (J0 : Rat)) := by
      unfold Close3 ZL at *; grind
    have hss' : m + 2 ≥ 4 → SameSidePStar (ZL (liftFrom (j_c - 2 * g_c * (q1 - 3 / 4)) (tailH (ZH q1) (shift1 W1) 0)))
        (ZL (liftFrom (j_c - 2 * g_c * (q2 - 3 / 4)) (tailH (ZH q2) (shift1 W2) 0)))
        (ZL (liftFrom (j_c - 2 * g_c * (q3 - 3 / 4)) (tailH (ZH q3) (shift1 W3) 0))) := fun hm4 => by
      simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2 hret3
      exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
    exact hrec _ _ _ _ _ _ s1 s2 s3 _ _ _ hz1 hz2 hz3 hzc hss'
      (isAP_tailL hW_H (by unfold ZL; grind)) (Rat.le_trans ha ha'') h1 h2 h3

theorem enlarged_notD_of_seam {q1 q : Rat} (h1 : 486 / 1000 + eta < q1 ∧ q1 < 522 / 1000 - eta)
    (hc : -(1 / (J0 : Rat)) < q1 - q ∧ q1 - q < 1 / (J0 : Rat)) :
    ¬ (-d1 + eta < q ∧ q < 486 / 1000 - eta) := by
  have hJ := invJ0_lt_eta; grind

theorem enlarged_notDS_of_H {q1 q : Rat} (h1 : 522 / 1000 + eta < q1 ∧ q1 < 736 / 1000 - eta)
    (hc : -(1 / (J0 : Rat)) < q1 - q ∧ q1 - q < 1 / (J0 : Rat)) :
    ¬ (-d1 + eta < q ∧ q < 486 / 1000 - eta) ∧ ¬ (486 / 1000 + eta < q ∧ q < 522 / 1000 - eta) := by
  have hJ := invJ0_lt_eta; exact ⟨by grind, by grind⟩

theorem enlarged_notDSH_of_R {q1 q : Rat} (h1 : 736 / 1000 + eta < q1 ∧ q1 < 754 / 1000 - eta)
    (hc : -(1 / (J0 : Rat)) < q1 - q ∧ q1 - q < 1 / (J0 : Rat)) :
    ¬ (-d1 + eta < q ∧ q < 486 / 1000 - eta) ∧
    ¬ (486 / 1000 + eta < q ∧ q < 522 / 1000 - eta) ∧
    ¬ (522 / 1000 + eta < q ∧ q < 736 / 1000 - eta) := by
  have hJ := invJ0_lt_eta; exact ⟨by grind, by grind, by grind⟩

theorem close3_ZL {q1 q2 q3 : Rat} (hc : Close3 q1 q2 q3 (1 / (J0 : Rat))) :
    Close3 (ZL q1) (ZL q2) (ZL q3) (10 / (J0 : Rat)) := by
  have hJp := invJ0_pos; unfold Close3 ZL at *; grind

theorem close3_ZH {q1 q2 q3 : Rat} (hc : Close3 q1 q2 q3 (1 / (J0 : Rat))) :
    Close3 (ZH q1) (ZH q2) (ZH q3) (10 / (J0 : Rat)) := by
  have hJp := invJ0_pos; unfold Close3 ZH at *; grind

set_option maxHeartbeats 600000 in
/-- Conclusion 1: For ANY accepted AP triple with Close3 p (10/J0) and SameSidePStar,
    min 2 (a1 + a3 - 2*a2) ≤ blockScoreAux a1 qs1 + blockScoreAux a3 qs3 - 2 * blockScoreAux a2 qs2. -/
theorem runBlock_sync_mono : ∀ (n : Nat) (p1 p2 p3 : Rat) (W1 W2 W3 : Nat → Rat)
    (qs1 qs2 qs3 : List Rat) (a1 a2 a3 : Rat),
    InStateI p1 → InStateI p2 → InStateI p3 →
    Close3 p1 p2 p3 (10 / (J0 : Rat)) →
    (n ≥ 4 → SameSidePStar p1 p2 p3) →
    IsAP W1 W2 W3 →
    0 ≤ a1 + a3 - 2 * a2 →
    runBlock n p1 W1 = some qs1 →
    runBlock n p2 W2 = some qs2 →
    runBlock n p3 W3 = some qs3 →
    min 2 (a1 + a3 - 2 * a2) ≤ blockScoreAux a1 qs1 + blockScoreAux a3 qs3 - 2 * blockScoreAux a2 qs2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p1 p2 p3 W1 W2 W3 qs1 qs2 qs3 a1 a2 a3 hp1 hp2 hp3 hpc hss hW ha hr1 hr2 hr3
    match n with
    | 0 =>
      simp only [runBlock, Option.some.injEq] at hr1 hr2 hr3
      subst hr1; subst hr2; subst hr3
      simp only [blockScoreAux]; exact rat_min_le_right _ _
    | 1 =>
      unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
      split at hr1
      · split at hr2
        · split at hr3
          · rename_i hc1 hc2 hc3
            simp only [Option.some.injEq] at hr1 hr2 hr3
            subst hr1; subst hr2; subst hr3
            simp only [blockScoreAux]
            have h1 := of_decide_eq_true hc1
            have h2 := of_decide_eq_true hc2
            have h3 := of_decide_eq_true hc3
            obtain ⟨k, hk⟩ := liftFrom_ap_int (lo1 := 8/100) (lo2 := 8/100) (lo3 := 8/100) (hW 0)
            have hlo : (-1 : Int) < k := int_lt_of_rat_lt (by simpa using (by unfold eta at *; grind : (-1 : Rat) < (k : Rat)))
            have hhi : k < (1 : Int) := int_lt_of_rat_lt (by simpa using (by unfold eta at *; grind : (k : Rat) < (1 : Rat)))
            have hk0 : k = 0 := by omega
            subst hk0; simp at hk
            have hacc := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) hk (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
            exact Rat.le_trans (rat_min_le_right _ _) (by grind)
          · simp at hr3
        · simp at hr2
      · simp at hr1
    | 2 =>
      exact stepOrd_sync_mono (by omega)
        (m_floor_ge hp1) (m_floor_le hp1) (C_cap_le p1)
        (m_floor_ge hp2) (m_floor_le hp2) (C_cap_le p2)
        (m_floor_ge hp3) (m_floor_le hp3) (C_cap_le p3)
        (m_floor_close3 hpc) (C_cap_le_m_floor_add p2) hW ha
        (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => ih 1 (by omega) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
        hr1 hr2 hr3 (by omega)
    | 3 =>
      exact stepOrd_sync_mono (by omega)
        (m_floor_ge hp1) (m_floor_le hp1) (C_cap_le p1)
        (m_floor_ge hp2) (m_floor_le hp2) (C_cap_le p2)
        (m_floor_ge hp3) (m_floor_le hp3) (C_cap_le p3)
        (m_floor_close3 hpc) (C_cap_le_m_floor_add p2) hW ha
        (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => ih 2 (by omega) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
        hr1 hr2 hr3 (by omega)
    | m + 4 =>
      obtain ⟨hl1, hq1_all⟩ := runBlock_ok (m + 4) p1 W1 qs1 hp1 hr1
      obtain ⟨hl2, hq2_all⟩ := runBlock_ok (m + 4) p2 W2 qs2 hp2 hr2
      obtain ⟨hl3, hq3_all⟩ := runBlock_ok (m + 4) p3 W3 qs3 hp3 hr3
      by_cases hstop : 2 ≤ a1 + a3 - 2 * a2
      · have hm : min 2 (a1 + a3 - 2 * a2) = 2 := by
          change (if 2 ≤ a1 + a3 - 2 * a2 then 2 else _) = 2; simp [hstop]
        rw [hm]
        exact scoreAux_stopped qs1 qs2 qs3 a1 a2 a3 (by omega) (by omega) hq1_all hq2_all hq3_all hstop
      · have hm_le : min 2 (a1 + a3 - 2 * a2) ≤ a1 + a3 - 2 * a2 := rat_min_le_right _ _
        have hm_le2 : min 2 (a1 + a3 - 2 * a2) ≤ 2 := rat_min_le_left _ _
        rcases hss (by omega) with ⟨hp1l, hp2l, hp3l⟩ | ⟨hp1g, hp2g, hp3g⟩
        · unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
          rw [decide_eq_true hp1l] at hr1; rw [decide_eq_true hp2l] at hr2; rw [decide_eq_true hp3l] at hr3
          simp only [↓reduceIte] at hr1 hr2 hr3
          exact stepOrd_sync_mono (by omega)
            (m_floor_ge hp1) (m_floor_le hp1) (C_cap_le p1)
            (m_floor_ge hp2) (m_floor_le hp2) (C_cap_le p2)
            (m_floor_ge hp3) (m_floor_le hp3) (C_cap_le p3)
            (m_floor_close3 hpc) (C_cap_le_m_floor_add p2) hW ha
            (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => ih (m + 3) (by omega) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
            hr1 hr2 hr3 (fun _ => rfl)
        · have hheadE : ∀ (p : Rat) (W : Nat → Rat) (qs : List Rat),
              p_star ≤ p → runBlock (m + 4) p W = some qs →
              ∃ tl, qs = liftFrom (-d1) (W 0) :: tl := by
            intro p W qs hpg hr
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
          obtain ⟨tl1, htl1⟩ := hheadE p1 W1 qs1 hp1g hr1
          obtain ⟨tl2, htl2⟩ := hheadE p2 W2 qs2 hp2g hr2
          obtain ⟨tl3, htl3⟩ := hheadE p3 W3 qs3 hp3g hr3
          have hq1_r : -1 / 8 < liftFrom (-d1) (W1 0) ∧ liftFrom (-d1) (W1 0) < 7 / 8 := hq1_all _ (by rw [htl1]; simp)
          have hq2_r : -1 / 8 < liftFrom (-d1) (W2 0) ∧ liftFrom (-d1) (W2 0) < 7 / 8 := hq2_all _ (by rw [htl2]; simp)
          have hq3_r : -1 / 8 < liftFrom (-d1) (W3 0) ∧ liftFrom (-d1) (W3 0) < 7 / 8 := hq3_all _ (by rw [htl3]; simp)
          rcases ap_int_cases hq1_r hq2_r hq3_r (liftFrom_ap_int (hW 0)) with hneg | hzero | hpos
          · exact False.elim (neg_carry_enlarged hp1g hp2g hp3g hW hr1 hr2 hr3 hneg)
          · by_cases hsep : 1 / (J0 : Rat) ≤ liftFrom (-d1) (W1 0) - liftFrom (-d1) (W3 0) ∨
                            1 / (J0 : Rat) ≤ liftFrom (-d1) (W3 0) - liftFrom (-d1) (W1 0)
            · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
              have hstep := step_gap_pays ha hzero hsep
              have hres := scoreAux_stopped tl1 tl2 tl3 _ _ _
                (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
                (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
                (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
                (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
                (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
                hstep
              exact Rat.le_trans hm_le2 hres
            · have hqc := close3_of_zero_sep hzero hsep
              have hJ := invJ0_lt_eta
              have hJp := invJ0_pos
              rw [htl1, htl2, htl3]; simp only [blockScoreAux]
              have hacc := step_zero_pays ha (by grind : (0 : Rat) ≤ 0) hzero (if h : (0 : Rat) ≤ _ then Or.inl h else Or.inr (by grind))
              have ha' : a1 + a3 - 2 * a2 ≤
                  ((A_star : Rat) * a1 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W1 0) + 1 / 8) * (liftFrom (-d1) (W1 0) + 1 / 8)) +
                  ((A_star : Rat) * a3 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W3 0) + 1 / 8) * (liftFrom (-d1) (W3 0) + 1 / 8)) -
                  2 * ((A_star : Rat) * a2 + ((4 * J0 ^ 2 : Nat) : Rat) * (liftFrom (-d1) (W2 0) + 1 / 8) * (liftFrom (-d1) (W2 0) + 1 / 8)) := by grind
              apply Rat.le_trans (rat_le_min hm_le2 (Rat.le_trans hm_le ha'))
              unfold runBlock at hr1 hr2 hr3; dsimp only at hr1 hr2 hr3
              rw [decide_eq_false (by grind : ¬ (p1 < p_star))] at hr1
              rw [decide_eq_false (by grind : ¬ (p2 < p_star))] at hr2
              rw [decide_eq_false (by grind : ¬ (p3 < p_star))] at hr3
              simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3
              split at hr1
              · -- All Direct L
                rename_i hc1; have hc1' := of_decide_eq_true hc1
                split at hr1
                · rename_i hret1
                  cases h1 : runBlock (m + 3) _ _ with
                  | none => rw [h1] at hr1; simp at hr1
                  | some r1 =>
                    rw [h1, htl1] at hr1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1
                    have heq1 : r1 = tl1 := hr1.2; subst heq1
                    split at hr2
                    · rename_i hc2; split at hr2
                      · rename_i hret2
                        cases h2 : runBlock (m + 3) _ _ with
                        | none => rw [h2] at hr2; simp at hr2
                        | some r2 =>
                          rw [h2, htl2] at hr2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr2
                          have heq2 : r2 = tl2 := hr2.2; subst heq2
                          split at hr3
                          · rename_i hc3; split at hr3
                            · rename_i hret3
                              cases h3 : runBlock (m + 3) _ _ with
                              | none => rw [h3] at hr3; simp at hr3
                              | some r3 =>
                                rw [h3, htl3] at hr3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr3
                                have heq3 : r3 = tl3 := hr3.2; subst heq3
                                obtain ⟨_, hz1⟩ := directL_range hc1'
                                obtain ⟨_, hz2⟩ := directL_range (of_decide_eq_true hc2)
                                obtain ⟨_, hz3⟩ := directL_range (of_decide_eq_true hc3)
                                have hzc := close3_ZL hqc
                                have hss' : m + 3 ≥ 4 → SameSidePStar (ZL (liftFrom (-d1) (W1 0))) (ZL (liftFrom (-d1) (W2 0))) (ZL (liftFrom (-d1) (W3 0))) := fun hm4 => by
                                  simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2 hret3
                                  exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                exact ih (m + 3) (by omega) _ _ _ _ _ _ r1 r2 r3 _ _ _
                                  hz1 hz2 hz3 hzc hss' (isAP_tailL hW (by unfold ZL; grind)) (Rat.le_trans ha ha') h1 h2 h3
                            · simp at hr3
                          · exfalso; unfold Close3 at hqc
                            split at hr3
                            · rename_i _ hc3; have := (of_decide_eq_true hc3).1; grind
                            · split at hr3
                              · rename_i _ _ hc3; have := (of_decide_eq_true hc3).1; grind
                              · split at hr3
                                · rename_i _ _ _ hc3; have := (of_decide_eq_true hc3).1; grind
                                · simp at hr3
                      · simp at hr2
                    · exfalso; unfold Close3 at hqc
                      split at hr2
                      · rename_i _ hc2; have := (of_decide_eq_true hc2).1; grind
                      · split at hr2
                        · rename_i _ _ hc2; have := (of_decide_eq_true hc2).1; grind
                        · split at hr2
                          · rename_i _ _ _ hc2; have := (of_decide_eq_true hc2).1; grind
                          · simp at hr2
                · simp at hr1
              · split at hr1
                · -- All Seam
                  rename_i _ hc1; have hc1' := of_decide_eq_true hc1
                  rw [decide_eq_false (enlarged_notD_of_seam hc1' hqc.1)] at hr2; simp only [Bool.false_eq_true, ↓reduceIte] at hr2
                  rw [decide_eq_false (enlarged_notD_of_seam hc1' hqc.2.2)] at hr3; simp only [Bool.false_eq_true, ↓reduceIte] at hr3
                  split at hr2
                  · rename_i hc2; split at hr3
                    · rename_i hc3
                      rw [htl1] at hr1; rw [htl2] at hr2; rw [htl3] at hr3
                      exact enlarged_seam_sync_mono hc1' (of_decide_eq_true hc2) (of_decide_eq_true hc3)
                        hzero hqc hW (Rat.le_trans ha ha')
                        (by rw [htl1] at hl1; simp at hl1; omega)
                        (by rw [htl2] at hl2; simp at hl2; omega)
                        (by rw [htl3] at hl3; simp at hl3; omega)
                        (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
                        (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
                        (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
                        (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => ih (m + 1) (by omega) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
                        hr1 hr2 hr3
                    · exfalso; unfold Close3 at hqc
                      split at hr3
                      · rename_i _ hc3; have := (of_decide_eq_true hc3).1; grind
                      · split at hr3
                        · rename_i _ _ hc3; have := (of_decide_eq_true hc3).1; grind
                        · simp at hr3
                  · exfalso; unfold Close3 at hqc
                    split at hr2
                    · rename_i _ hc2; have := (of_decide_eq_true hc2).1; grind
                    · split at hr2
                      · rename_i _ _ hc2; have := (of_decide_eq_true hc2).1; grind
                      · simp at hr2
                · split at hr1
                  · -- All Enlarged H
                    rename_i _ _ hc1; have hc1' := of_decide_eq_true hc1
                    rw [decide_eq_false (enlarged_notDS_of_H hc1' hqc.1).1, decide_eq_false (enlarged_notDS_of_H hc1' hqc.1).2] at hr2
                    rw [decide_eq_false (enlarged_notDS_of_H hc1' hqc.2.2).1, decide_eq_false (enlarged_notDS_of_H hc1' hqc.2.2).2] at hr3
                    simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                    split at hr1
                    · rename_i hret1
                      cases h1 : runBlock (m + 3) _ _ with
                      | none => rw [h1] at hr1; simp at hr1
                      | some r1 =>
                        rw [h1, htl1] at hr1; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr1
                        have heq1 : r1 = tl1 := hr1.2; subst heq1
                        split at hr2
                        · rename_i hc2; split at hr2
                          · rename_i hret2
                            cases h2 : runBlock (m + 3) _ _ with
                            | none => rw [h2] at hr2; simp at hr2
                            | some r2 =>
                              rw [h2, htl2] at hr2; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr2
                              have heq2 : r2 = tl2 := hr2.2; subst heq2
                              split at hr3
                              · rename_i hc3; split at hr3
                                · rename_i hret3
                                  cases h3 : runBlock (m + 3) _ _ with
                                  | none => rw [h3] at hr3; simp at hr3
                                  | some r3 =>
                                    rw [h3, htl3] at hr3; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hr3
                                    have heq3 : r3 = tl3 := hr3.2; subst heq3
                                    obtain ⟨_, hz1⟩ := ordH_enlarged_range hc1'
                                    obtain ⟨_, hz2⟩ := ordH_enlarged_range (of_decide_eq_true hc2)
                                    obtain ⟨_, hz3⟩ := ordH_enlarged_range (of_decide_eq_true hc3)
                                    have hzc := close3_ZH hqc
                                    have hss' : m + 3 ≥ 4 → SameSidePStar (ZH (liftFrom (-d1) (W1 0))) (ZH (liftFrom (-d1) (W2 0))) (ZH (liftFrom (-d1) (W3 0))) := fun hm4 => by
                                      simp only [returnOk, hm4, ↓reduceIte] at hret1 hret2 hret3
                                      exact sameSidePStar_of_returnOk hzc (of_decide_eq_true hret1) (of_decide_eq_true hret2) (of_decide_eq_true hret3)
                                    exact ih (m + 3) (by omega) _ _ _ _ _ _ r1 r2 r3 _ _ _
                                      hz1 hz2 hz3 hzc hss' (isAP_tailH hW (by unfold ZH; grind)) (Rat.le_trans ha ha') h1 h2 h3
                                · simp at hr3
                              · split at hr3
                                · rename_i _ hc3; exfalso; have := (of_decide_eq_true hc3).1; unfold Close3 at hqc; grind
                                · simp at hr3
                          · simp at hr2
                        · split at hr2
                          · rename_i _ hc2; exfalso; have := (of_decide_eq_true hc2).1; unfold Close3 at hqc; grind
                          · simp at hr2
                    · simp at hr1
                  · split at hr1
                    · -- All Restricted
                      rename_i _ _ _ hc1; have hc1' := of_decide_eq_true hc1
                      rw [decide_eq_false (enlarged_notDSH_of_R hc1' hqc.1).1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.1).2.1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.1).2.2] at hr2
                      rw [decide_eq_false (enlarged_notDSH_of_R hc1' hqc.2.2).1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.2.2).2.1, decide_eq_false (enlarged_notDSH_of_R hc1' hqc.2.2).2.2] at hr3
                      simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3
                      split at hr2
                      · rename_i hc2; split at hr3
                        · rename_i hc3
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
                                            exact enlarged_restr_sync_mono hc1' (of_decide_eq_true hc2) (of_decide_eq_true hc3)
                                              hzero hW (Rat.le_trans ha ha')
                                              (by rw [htl1] at hl1; simp at hl1; omega)
                                              (by rw [htl2] at hl2; simp at hl2; omega)
                                              (by rw [htl3] at hl3; simp at hl3; omega)
                                              (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
                                              (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
                                              (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
                                              (fun p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3 => ih (m + 2) (by omega) p1 p2 p3 V1 V2 V3 t1 t2 t3 b1 b2 b3)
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
          · rw [htl1, htl2, htl3]; simp only [blockScoreAux]
            have hstep := step_wrap_pays ha hq2_r hpos
            have hres := scoreAux_stopped tl1 tl2 tl3 _ _ _
              (by rw [htl1] at hl1; rw [htl2] at hl2; simp at hl1 hl2; omega)
              (by rw [htl3] at hl3; rw [htl2] at hl2; simp at hl3 hl2; omega)
              (fun x hx => hq1_all x (by rw [htl1]; simp [hx]))
              (fun x hx => hq2_all x (by rw [htl2]; simp [hx]))
              (fun x hx => hq3_all x (by rw [htl3]; simp [hx]))
              hstep
            exact Rat.le_trans hm_le2 hres

end FoldPay

#print axioms FoldPay.runBlock_sync_mono
