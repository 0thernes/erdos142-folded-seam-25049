module
public import FoldRat
public import Envelope

@[expose] public section

/-! Concrete trimmed folded-seam block automaton and multi-block family (S, F, H, w)
for FoldEnvelope.Family J_budget. -/
namespace FoldChart
open IntervalCut FoldRat
open FoldScale (s B Q)

-- Tiny Rat min/max helpers (pure Std).
theorem rat_min_le_left (x y : Rat) : min x y ≤ x := by
  change (if x ≤ y then x else y) ≤ x; split <;> grind
theorem rat_min_le_right (x y : Rat) : min x y ≤ y := by
  change (if x ≤ y then x else y) ≤ y; split <;> grind
theorem rat_le_min {a x y : Rat} (h1 : a ≤ x) (h2 : a ≤ y) : a ≤ min x y := by
  change a ≤ (if x ≤ y then x else y); split <;> grind
theorem rat_le_max_left (x y : Rat) : x ≤ max x y := by
  change x ≤ (if x ≤ y then y else x); split <;> grind
theorem rat_le_max_right (x y : Rat) : y ≤ max x y := by
  change y ≤ (if x ≤ y then y else x); split <;> grind
theorem rat_max_le {x y a : Rat} (h1 : x ≤ a) (h2 : y ≤ a) : max x y ≤ a := by
  change (if x ≤ y then y else x) ≤ a; split <;> grind

-- Exact rational parameters (Folded-Seam.tex pp. 2-3, Odd-Grid.tex p. 1).
def b_c : Rat := 19 / 16
def g_c : Rat := -1 / 6
def j_c : Rat := 95 / 1000
def H_c : Rat := 195 / 1000
def d1 : Rat := 14 / 1000
def d2 : Rat := 4 / 1000
def a_c : Rat := -293 / 1000
def ap_c : Rat := -257 / 1000
def lam : Rat := 3629 / 6250

def A_c : Rat := 1 / 36
def B_c : Rat := 29 / 96
def L0 : Rat := 65 / 144
def c0 : Rat := 43 / 48
def x0 : Rat := -109 / 3600
def kap : Rat := -179 / 900
def beta1 : Rat := 629 / 1800

def beta (i : Nat) : Rat := beta1 * kap ^ i

def p_star : Rat := 1016 / 2375
def P_star : Rat := 253 / 360
def eta : Rat := 1 / 10000000000

def J0 : Nat := 10000000000000
def A_star : Nat := 4 * J0 ^ 2 + 1
def J_budget : Nat := 4 * A_star ^ s

theorem J_budget_pos : 0 < J_budget := by
  unfold J_budget A_star
  exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

theorem B_pos : 0 < B := by decide

-- Floor, cap, and state maps.
def m_floor (p : Rat) : Rat := max (g_c * p / 2) (min (b_c * p / 2 - 1 / 4) 0)
def C_cap (p : Rat) : Rat := min (1 / 2 + b_c * p / 2) (3 / 4)
def ZL (q : Rat) : Rat := 2 * q - 1 / 3
def ZH (q : Rat) : Rat := 8 / 3 - 4 * q

/-- Unique representative of x (mod 1) in [lo, lo + 1). -/
def liftFrom (lo x : Rat) : Rat := lo + frac (x - lo)

theorem liftFrom_ge (lo x : Rat) : lo ≤ liftFrom lo x := by
  unfold liftFrom; have := frac_nonneg (x - lo); grind

theorem liftFrom_lt (lo x : Rat) : liftFrom lo x < lo + 1 := by
  unfold liftFrom; have := frac_lt_one (x - lo); grind

-- Tail updates (1), (2), (3) (index 0 is the next unread coordinate).
def shift1 (W : Nat → Rat) : Nat → Rat := fun i => W (i + 1)
def tailL (z : Rat) (W : Nat → Rat) : Nat → Rat := fun i => W i + beta i * z
def tailH (z : Rat) (W : Nat → Rat) : Nat → Rat := fun i => -2 * W i + 1 / 2 + beta i * z

def tailLowFold (r xD : Rat) (W : Nat → Rat) : Nat → Rat :=
  fun i => W (i + 2) + beta (i + 1) * (2 / 3 + 2 * r) + beta i * xD

def tailHighFold (r yV : Rat) (W : Nat → Rat) : Nat → Rat :=
  fun i => -2 * W (i + 2) + 1 / 2 + beta (i + 1) * (2 / 3 - 4 * r) + beta i * yV

-- Seam geometry helpers.
def seamL (r : Rat) : Rat := L0 - 2 * (b_c - g_c) * r
def seamU (r : Rat) : Rat := (1 + seamL r) / 2
def seamC (r : Rat) : Rat := c0 - 2 * b_c * r
def seamXD (r u : Rat) : Rat := x0 + u + 2 * b_c * r
def seamYV (r u : Rat) : Rat := 2 * (seamC r - u) - 1 / 3
def seamX0 (r u : Rat) : Rat := min (a_c + 2 * u) (seamXD r u)
def seamX1 (u : Rat) : Rat := ap_c + 2 * u
def seamY (r u : Rat) : Rat := min (-a_c - ap_c - 2 * (2 * u - 1)) (seamYV r u)

/-- Sheet selector e ∈ {0, 1} for input w_in at seam offset r, recorded u. -/
def isSheetZero (r w_in u : Rat) : Bool :=
  let theta := w_in + beta1 * (2 / 3 + 2 * r)
  let thetaBase := B_c - 2 * A_c - j_c + b_c * r + u / 2
  decide (frac (theta - thetaBase) = 0)

def returnOk (n' : Nat) (z : Rat) : Bool :=
  if n' ≥ 4 then decide (z < p_star - eta ∨ p_star + eta < z) else true

/-- Single ordinary/forced step on floor M, cap C, given continuation cont : Rat → (Nat → Rat) → Option (List Rat). -/
def stepOrd (M C : Rat) (W : Nat → Rat) (checkRet : Bool) (n' : Nat)
    (cont : Rat → (Nat → Rat) → Option (List Rat)) : Option (List Rat) :=
  let q := liftFrom M (W 0)
  let hiL := min (M + 1 / 2) C
  if decide (M + eta < q ∧ q < hiL - eta) then
    let z := ZL q
    if !checkRet || returnOk n' z then
      (cont z (tailL z (shift1 W))).map (q :: ·)
    else none
  else if decide (M + 1 / 2 + eta < q ∧ q < C - eta) then
    let z := ZH q
    if !checkRet || returnOk n' z then
      (cont z (tailH z (shift1 W))).map (q :: ·)
    else none
  else none

/-- Trimmed block automaton (Odd-Grid.tex p. 1, Folded-Seam.tex pp. 2-3). -/
def runBlock : Nat → Rat → (Nat → Rat) → Option (List Rat)
  | 0, _, _ => some []
  | 1, _, W =>
    let q := liftFrom (8 / 100) (W 0)
    if decide (8 / 100 + eta < q ∧ q < 12 / 100 - eta) then some [q] else none
  | 2, p, W =>
    stepOrd (m_floor p) (C_cap p) W false 1 (runBlock 1)
  | 3, p, W =>
    stepOrd (m_floor p) (C_cap p) W false 2 (runBlock 2)
  | n + 4, p, W =>
    if decide (p < p_star) then
      stepOrd (m_floor p) (C_cap p) W true (n + 3) (runBlock (n + 3))
    else
      let q := liftFrom (-d1) (W 0)
      if decide (-d1 + eta < q ∧ q < 486 / 1000 - eta) then
        let z := ZL q
        if returnOk (n + 3) z then
          (runBlock (n + 3) z (tailL z (shift1 W))).map (q :: ·)
        else none
      else if decide (486 / 1000 + eta < q ∧ q < 522 / 1000 - eta) then
        let r := q - 1 / 2
        let L := seamL r
        let U := seamU r
        let c := seamC r
        let w_in := W 1
        let phi := -2 * w_in + 1 / 2 + beta1 * (2 / 3 - 4 * r)
        let u := liftFrom 0 (c - phi)
        let sh0 := isSheetZero r w_in u
        if decide (eta < u ∧ u < L - eta) then
          let xD := seamXD r u
          let X0 := seamX0 r u
          let X1 := seamX1 u
          let M := max (m_floor X0) (m_floor X1)
          let C := if sh0 then C_cap X0 else C_cap X1
          (stepOrd M C (tailLowFold r xD W) true (n + 1) (runBlock (n + 1))).map (fun tl => q :: u :: tl)
        else if decide (L + eta < u ∧ u < U - eta) then
          let sheetOk :=
            if sh0 then decide (u < P_star - eta ∨ P_star + eta < u)
            else decide (u < P_star - eta)
          if sheetOk then
            let yV := seamYV r u
            let Y := seamY r u
            (stepOrd (m_floor Y) (C_cap Y) (tailHighFold r yV W) true (n + 1) (runBlock (n + 1))).map (fun tl => q :: u :: tl)
          else none
        else none
      else if decide (522 / 1000 + eta < q ∧ q < 736 / 1000 - eta) then
        let z := ZH q
        if returnOk (n + 3) z then
          (runBlock (n + 3) z (tailH z (shift1 W))).map (q :: ·)
        else none
      else if decide (736 / 1000 + eta < q ∧ q < 754 / 1000 - eta) then
        let h := q - 3 / 4
        let z1 := ZH q
        let W1 := tailH z1 (shift1 W)
        let loT := j_c - 2 * g_c * h
        let hiT := H_c - 2 * b_c * h
        let t := liftFrom loT (W1 0)
        if decide (loT + eta < t ∧ t < hiT - eta) then
          let z2 := ZL t
          if returnOk (n + 2) z2 then
            (runBlock (n + 2) z2 (tailL z2 (shift1 W1))).map (fun tl => q :: t :: tl)
          else none
        else none
      else none

/-- Rational block score f_b (Odd-Grid.tex p. 2):
f ← A_star * f + 4 * J0^2 * (q + 1/8)^2. -/
def blockScoreAux (acc : Rat) : List Rat → Rat
  | [] => acc
  | q :: qs =>
    let w := q + 1 / 8
    blockScoreAux ((A_star : Rat) * acc + ((4 * J0 ^ 2 : Nat) : Rat) * w * w) qs

def blockScore (qs : List Rat) : Rat := blockScoreAux 0 qs

theorem blockScoreAux_bounds (acc : Rat) (qs : List Rat) (M : Rat)
    (hacc0 : 0 ≤ acc) (haccM : acc ≤ M)
    (hq : ∀ q ∈ qs, -1 / 8 < q ∧ q < 7 / 8) :
    0 ≤ blockScoreAux acc qs ∧
    blockScoreAux acc qs < ((A_star : Rat) ^ qs.length) * (M + 1) := by
  induction qs generalizing acc M with
  | nil =>
    simp only [blockScoreAux, List.length_nil]
    have hp0 : (A_star : Rat) ^ 0 = 1 := rfl
    rw [hp0]
    grind
  | cons q qs ih =>
    simp only [blockScoreAux, List.length_cons]
    have hq0 := hq q (by simp)
    have hw0 : 0 < q + 1 / 8 := by grind
    have hw1 : q + 1 / 8 < 1 := by grind
    have hsq0 : 0 ≤ (q + 1 / 8) * (q + 1 / 8) :=
      Rat.mul_nonneg (by grind) (by grind)
    have hsq1 : (q + 1 / 8) * (q + 1 / 8) < 1 := by
      have h1 : (q + 1 / 8) * (q + 1 / 8) < 1 * (q + 1 / 8) :=
        Rat.mul_lt_mul_of_pos_right hw1 hw0
      grind
    have hApos_n : 0 < A_star := by unfold A_star; omega
    have hApos : (0 : Rat) < (A_star : Rat) := by exact_mod_cast hApos_n
    have h4J_n : 0 < 4 * J0 ^ 2 := by unfold J0; decide
    have h4J : (0 : Rat) < ((4 * J0 ^ 2 : Nat) : Rat) := by exact_mod_cast h4J_n
    have hAeq : (A_star : Rat) = ((4 * J0 ^ 2 : Nat) : Rat) + 1 := by
      unfold A_star; push_cast; rfl
    have hnext0 : 0 ≤ (A_star : Rat) * acc + ((4 * J0 ^ 2 : Nat) : Rat) * (q + 1 / 8) * (q + 1 / 8) := by
      have h1 : 0 ≤ (A_star : Rat) * acc := Rat.mul_nonneg (by grind) hacc0
      have h2 : 0 ≤ ((4 * J0 ^ 2 : Nat) : Rat) * ((q + 1 / 8) * (q + 1 / 8)) :=
        Rat.mul_nonneg (by grind) hsq0
      have h3 : ((4 * J0 ^ 2 : Nat) : Rat) * (q + 1 / 8) * (q + 1 / 8) =
          ((4 * J0 ^ 2 : Nat) : Rat) * ((q + 1 / 8) * (q + 1 / 8)) := by grind
      grind
    have hnextM : (A_star : Rat) * acc + ((4 * J0 ^ 2 : Nat) : Rat) * (q + 1 / 8) * (q + 1 / 8) ≤
        (A_star : Rat) * M + ((4 * J0 ^ 2 : Nat) : Rat) := by
      have h1 : (A_star : Rat) * acc ≤ (A_star : Rat) * M :=
        Rat.mul_le_mul_of_nonneg_left haccM (by grind)
      have h2 : ((4 * J0 ^ 2 : Nat) : Rat) * ((q + 1 / 8) * (q + 1 / 8)) ≤ ((4 * J0 ^ 2 : Nat) : Rat) * 1 :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      have h3 : ((4 * J0 ^ 2 : Nat) : Rat) * (q + 1 / 8) * (q + 1 / 8) =
          ((4 * J0 ^ 2 : Nat) : Rat) * ((q + 1 / 8) * (q + 1 / 8)) := by grind
      grind
    obtain ⟨hb0, hb1⟩ := ih _ ((A_star : Rat) * M + ((4 * J0 ^ 2 : Nat) : Rat)) hnext0 hnextM
      (fun x hx => hq x (by simp [hx]))
    refine ⟨hb0, ?_⟩
    have hpow : (A_star : Rat) ^ (qs.length + 1) * (M + 1) =
        (A_star : Rat) ^ qs.length * ((A_star : Rat) * M + ((4 * J0 ^ 2 : Nat) : Rat) + 1) := by
      rw [Rat.pow_succ, hAeq]
      grind
    rw [hpow]
    exact hb1

theorem blockScore_bounds (qs : List Rat)
    (hq : ∀ q ∈ qs, -1 / 8 < q ∧ q < 7 / 8) :
    0 ≤ blockScore qs ∧ blockScore qs < ((A_star ^ qs.length : Nat) : Rat) := by
  have h := blockScoreAux_bounds 0 qs 0 (by grind) (by grind) hq
  refine ⟨h.1, ?_⟩
  have heq : ((A_star ^ qs.length : Nat) : Rat) = ((A_star : Rat) ^ qs.length) * (0 + 1) := by
    push_cast
    grind
  rw [heq]
  exact h.2

-- Range bounds (standalone small-context lemmas so compilation is instant).
def InStateI (p : Rat) : Prop := -11 / 20 ≤ p ∧ p ≤ 1

theorem m_floor_ge {p : Rat} (hp : InStateI p) : -1 / 12 ≤ m_floor p := by
  unfold m_floor g_c InStateI at *
  have h1 := rat_le_max_left (-1 / 6 * p / 2) (min (b_c * p / 2 - 1 / 4) 0)
  grind

theorem m_floor_le {p : Rat} (hp : InStateI p) : m_floor p ≤ 11 / 240 := by
  unfold m_floor g_c b_c InStateI at *
  have h1 : -1 / 6 * p / 2 ≤ 11 / 240 := by grind
  have h2 : min (19 / 16 * p / 2 - 1 / 4) 0 ≤ 0 := rat_min_le_right _ _
  exact rat_max_le h1 (by grind)

theorem C_cap_le (p : Rat) : C_cap p ≤ 3 / 4 :=
  rat_min_le_right _ _

theorem ord_L_range {M C q : Rat} (hMge : -1 / 12 ≤ M) (hMle : M ≤ 11 / 240) (hCle : C ≤ 3 / 4)
    (hc : M + eta < q ∧ q < min (M + 1 / 2) C - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ InStateI (ZL q) := by
  have hml := rat_min_le_left (M + 1 / 2) C
  have hmr := rat_min_le_right (M + 1 / 2) C
  unfold InStateI ZL eta at *; grind

theorem ord_H_range {M C q : Rat} (hMge : -1 / 12 ≤ M) (hCle : C ≤ 3 / 4)
    (hc : M + 1 / 2 + eta < q ∧ q < C - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ InStateI (ZH q) := by
  unfold InStateI ZH eta at *; grind

theorem directL_range {q : Rat} (hc : -d1 + eta < q ∧ q < 486 / 1000 - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ InStateI (ZL q) := by
  unfold InStateI ZL d1 eta at *; grind

theorem ordH_enlarged_range {q : Rat} (hc : 522 / 1000 + eta < q ∧ q < 736 / 1000 - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ InStateI (ZH q) := by
  unfold InStateI ZH eta at *; grind

theorem seam_low_range {q u : Rat}
    (hq : 486 / 1000 + eta < q ∧ q < 522 / 1000 - eta)
    (hu : eta < u ∧ u < seamL (q - 1 / 2) - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ (-1 / 8 < u ∧ u < 7 / 8) ∧
    (-1 / 12 ≤ max (m_floor (seamX0 (q - 1 / 2) u)) (m_floor (seamX1 u))) ∧
    (max (m_floor (seamX0 (q - 1 / 2) u)) (m_floor (seamX1 u)) ≤ 11 / 240) := by
  have hL : seamL (q - 1 / 2) < 1 / 2 := by
    unfold seamL L0 b_c g_c eta at *; grind
  have hq' : -1 / 8 < q ∧ q < 7 / 8 := by unfold eta at hq; grind
  have hu' : -1 / 8 < u ∧ u < 7 / 8 := by unfold eta at hu; grind
  have hX0 : InStateI (seamX0 (q - 1 / 2) u) := by
    unfold InStateI seamX0 seamXD a_c x0 b_c eta at *
    have h1 : -11 / 20 ≤ -293 / 1000 + 2 * u := by grind
    have h2 : -11 / 20 ≤ -109 / 3600 + u + 2 * (19 / 16) * (q - 1 / 2) := by grind
    have h3 : -293 / 1000 + 2 * u ≤ 1 := by grind
    exact ⟨rat_le_min h1 h2, Rat.le_trans (rat_min_le_left _ _) h3⟩
  have hX1 : InStateI (seamX1 u) := by
    unfold InStateI seamX1 ap_c eta at *; grind
  exact ⟨hq', hu', Rat.le_trans (m_floor_ge hX0) (rat_le_max_left _ _),
    rat_max_le (m_floor_le hX0) (m_floor_le hX1)⟩

theorem seam_high_range {q u : Rat}
    (hq : 486 / 1000 + eta < q ∧ q < 522 / 1000 - eta)
    (hu : seamL (q - 1 / 2) + eta < u ∧ u < seamU (q - 1 / 2) - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ (-1 / 8 < u ∧ u < 7 / 8) ∧
    InStateI (seamY (q - 1 / 2) u) := by
  have hL : 39 / 100 < seamL (q - 1 / 2) := by
    unfold seamL L0 b_c g_c eta at *; grind
  have hU : seamU (q - 1 / 2) < 3 / 4 := by
    unfold seamU seamL L0 b_c g_c eta at *; grind
  have hq' : -1 / 8 < q ∧ q < 7 / 8 := by unfold eta at hq; grind
  have hu' : -1 / 8 < u ∧ u < 7 / 8 := by unfold eta at hu; grind
  have hY : InStateI (seamY (q - 1 / 2) u) := by
    unfold InStateI seamY seamYV seamC a_c ap_c c0 b_c eta at *
    have h1 : -11 / 20 ≤ -(-293 / 1000) - -257 / 1000 - 2 * (2 * u - 1) := by grind
    have h2 : -11 / 20 ≤ 2 * (43 / 48 - 2 * (19 / 16) * (q - 1 / 2) - u) - 1 / 3 := by grind
    have h3 : -(-293 / 1000) - -257 / 1000 - 2 * (2 * u - 1) ≤ 1 := by grind
    exact ⟨rat_le_min h1 h2, Rat.le_trans (rat_min_le_left _ _) h3⟩
  exact ⟨hq', hu', hY⟩

theorem restricted_range {q t : Rat}
    (hq : 736 / 1000 + eta < q ∧ q < 754 / 1000 - eta)
    (ht : j_c - 2 * g_c * (q - 3 / 4) + eta < t ∧ t < H_c - 2 * b_c * (q - 3 / 4) - eta) :
    (-1 / 8 < q ∧ q < 7 / 8) ∧ (-1 / 8 < t ∧ t < 7 / 8) ∧ InStateI (ZL t) := by
  unfold InStateI ZL j_c H_c g_c b_c eta at *; grind

theorem terminal_range {q : Rat} (hq : 8 / 100 + eta < q ∧ q < 12 / 100 - eta) :
    -1 / 8 < q ∧ q < 7 / 8 := by
  unfold eta at hq; grind

theorem stepOrd_ok {M C : Rat} {W : Nat → Rat} {checkRet : Bool} {n' : Nat}
    {cont : Rat → (Nat → Rat) → Option (List Rat)} {qs : List Rat}
    (hMge : -1 / 12 ≤ M) (hMle : M ≤ 11 / 240) (hCle : C ≤ 3 / 4)
    (hcont : ∀ z W' tl, InStateI z → cont z W' = some tl →
      tl.length = n' ∧ ∀ q ∈ tl, -1 / 8 < q ∧ q < 7 / 8)
    (hstep : stepOrd M C W checkRet n' cont = some qs) :
    qs.length = n' + 1 ∧ ∀ q ∈ qs, -1 / 8 < q ∧ q < 7 / 8 := by
  unfold stepOrd at hstep
  dsimp only at hstep
  split at hstep
  · rename_i hcond
    split at hstep
    · cases hrec : cont (ZL (liftFrom M (W 0))) (tailL (ZL (liftFrom M (W 0))) (shift1 W)) with
      | none => rw [hrec] at hstep; simp at hstep
      | some tl =>
        rw [hrec] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep; subst hstep
        obtain ⟨hq, hz⟩ := ord_L_range hMge hMle hCle (of_decide_eq_true hcond)
        obtain ⟨hlen, htl⟩ := hcont _ _ tl hz hrec
        refine ⟨by simp [hlen], ?_⟩
        intro q hqm; simp only [List.mem_cons] at hqm
        rcases hqm with rfl | hqm
        · exact hq
        · exact htl q hqm
    · contradiction
  · split at hstep
    · rename_i _ hcond
      split at hstep
      · cases hrec : cont (ZH (liftFrom M (W 0))) (tailH (ZH (liftFrom M (W 0))) (shift1 W)) with
        | none => rw [hrec] at hstep; simp at hstep
        | some tl =>
          rw [hrec] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep; subst hstep
          obtain ⟨hq, hz⟩ := ord_H_range hMge hCle (of_decide_eq_true hcond)
          obtain ⟨hlen, htl⟩ := hcont _ _ tl hz hrec
          refine ⟨by simp [hlen], ?_⟩
          intro q hqm; simp only [List.mem_cons] at hqm
          rcases hqm with rfl | hqm
          · exact hq
          · exact htl q hqm
      · contradiction
    · contradiction

/-- Every accepted runBlock from p ∈ I produces length n and all recorded phases in (-1/8, 7/8). -/
theorem runBlock_ok : ∀ (n : Nat) (p : Rat) (W : Nat → Rat) (qs : List Rat),
    InStateI p → runBlock n p W = some qs →
    qs.length = n ∧ ∀ q ∈ qs, -1 / 8 < q ∧ q < 7 / 8 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p W qs hp hrun
    match n with
    | 0 =>
      simp only [runBlock, Option.some.injEq] at hrun
      subst hrun; exact ⟨rfl, by simp⟩
    | 1 =>
      simp only [runBlock] at hrun
      split at hrun
      · rename_i hcond
        simp only [Option.some.injEq] at hrun; subst hrun
        refine ⟨rfl, ?_⟩
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact terminal_range (of_decide_eq_true hcond)
      · contradiction
    | 2 =>
      unfold runBlock at hrun
      exact stepOrd_ok (m_floor_ge hp) (m_floor_le hp) (C_cap_le p)
        (fun z W' tl hz h => ih 1 (by omega) z W' tl hz h) hrun
    | 3 =>
      unfold runBlock at hrun
      exact stepOrd_ok (m_floor_ge hp) (m_floor_le hp) (C_cap_le p)
        (fun z W' tl hz h => ih 2 (by omega) z W' tl hz h) hrun
    | m + 4 =>
      unfold runBlock at hrun
      dsimp only at hrun
      split at hrun
      · exact stepOrd_ok (m_floor_ge hp) (m_floor_le hp) (C_cap_le p)
          (fun z W' tl hz h => ih (m + 3) (by omega) z W' tl hz h) hrun
      · split at hrun
        · rename_i _ hcond
          split at hrun
          · cases hrec : runBlock (m + 3) _ _ with
            | none => rw [hrec] at hrun; simp at hrun
            | some tl =>
              rw [hrec] at hrun; simp only [Option.map_some, Option.some.injEq] at hrun; subst hrun
              obtain ⟨hq, hz⟩ := directL_range (of_decide_eq_true hcond)
              obtain ⟨hlen, htl⟩ := ih (m + 3) (by omega) _ _ tl hz hrec
              refine ⟨by simp [hlen], ?_⟩
              intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hq
              · exact htl x hx
          · contradiction
        · split at hrun
          · rename_i _ _ hcond
            split at hrun
            · rename_i huc_b
              obtain ⟨hq_in, hu_in, hMge, hMle⟩ :=
                seam_low_range (of_decide_eq_true hcond) (of_decide_eq_true huc_b)
              have hCle : (if isSheetZero (liftFrom (-d1) (W 0) - 1 / 2) (W 1)
                  (liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2)))))
                  then C_cap (seamX0 (liftFrom (-d1) (W 0) - 1 / 2)
                    (liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2))))))
                  else C_cap (seamX1
                    (liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2))))))) ≤ 3 / 4 := by
                split <;> exact C_cap_le _
              cases hst : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
              | none => rw [hst] at hrun; simp at hrun
              | some tl =>
                rw [hst] at hrun; simp only [Option.map_some, Option.some.injEq] at hrun; subst hrun
                obtain ⟨hlen, htl⟩ := stepOrd_ok hMge hMle hCle
                  (fun z W' t2 hz h => ih (m + 1) (by omega) z W' t2 hz h) hst
                refine ⟨by simp [hlen], ?_⟩
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | rfl | hx
                · exact hq_in
                · exact hu_in
                · exact htl x hx
            · split at hrun
              · rename_i _ huc_b
                obtain ⟨hq_in, hu_in, hYI⟩ :=
                  seam_high_range (of_decide_eq_true hcond) (of_decide_eq_true huc_b)
                cases hsh : (if isSheetZero (liftFrom (-d1) (W 0) - 1 / 2) (W 1)
                    (liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2)))))
                    then decide (liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2)))) < P_star - eta ∨
                      P_star + eta < liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2)))))
                    else decide (liftFrom 0 (seamC (liftFrom (-d1) (W 0) - 1 / 2) - (-2 * W 1 + 1 / 2 + beta1 * (2 / 3 - 4 * (liftFrom (-d1) (W 0) - 1 / 2)))) < P_star - eta)) with
                | false => rw [hsh] at hrun; simp at hrun
                | true =>
                  rw [hsh] at hrun; simp only [↓reduceIte] at hrun
                  cases hst : stepOrd _ _ _ true (m + 1) (runBlock (m + 1)) with
                  | none => rw [hst] at hrun; simp at hrun
                  | some tl =>
                    rw [hst] at hrun; simp only [Option.map_some, Option.some.injEq] at hrun; subst hrun
                    obtain ⟨hlen, htl⟩ := stepOrd_ok (m_floor_ge hYI) (m_floor_le hYI) (C_cap_le _)
                      (fun z W' t2 hz h => ih (m + 1) (by omega) z W' t2 hz h) hst
                    refine ⟨by simp [hlen], ?_⟩
                    intro x hx; simp only [List.mem_cons] at hx
                    rcases hx with rfl | rfl | hx
                    · exact hq_in
                    · exact hu_in
                    · exact htl x hx
              · contradiction
          · split at hrun
            · rename_i _ _ _ hcond
              split at hrun
              · cases hrec : runBlock (m + 3) _ _ with
                | none => rw [hrec] at hrun; simp at hrun
                | some tl =>
                  rw [hrec] at hrun; simp only [Option.map_some, Option.some.injEq] at hrun; subst hrun
                  obtain ⟨hq, hz⟩ := ordH_enlarged_range (of_decide_eq_true hcond)
                  obtain ⟨hlen, htl⟩ := ih (m + 3) (by omega) _ _ tl hz hrec
                  refine ⟨by simp [hlen], ?_⟩
                  intro x hx; simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact hq
                  · exact htl x hx
              · contradiction
            · split at hrun
              · rename_i _ _ _ _ hcond
                split at hrun
                · rename_i htc_b
                  split at hrun
                  · cases hrec : runBlock (m + 2) _ _ with
                    | none => rw [hrec] at hrun; simp at hrun
                    | some tl =>
                      rw [hrec] at hrun; simp only [Option.map_some, Option.some.injEq] at hrun; subst hrun
                      obtain ⟨hq, ht, hz2⟩ := restricted_range (of_decide_eq_true hcond) (of_decide_eq_true htc_b)
                      obtain ⟨hlen, htl⟩ := ih (m + 2) (by omega) _ _ tl hz2 hrec
                      refine ⟨by simp [hlen], ?_⟩
                      intro x hx; simp only [List.mem_cons] at hx
                      rcases hx with rfl | rfl | hx
                      · exact hq
                      · exact ht
                      · exact htl x hx
                  · contradiction
                · contradiction
              · contradiction

-- Multi-block encoding: j < B^(s * m) encodes m blocks of s base-B digits.
def shiftDigit (j idx : Nat) : Nat := (j / B ^ idx) % B

def blockInput (t j b i r : Nat) : Rat :=
  ((shiftDigit j (b * s + r) : Rat) / (B : Rat)) +
  ((i : Rat) / ((Q t ^ (b * s + r + 1) : Nat) : Rat))

def blockRes (t j b i : Nat) : Option (List Rat) :=
  runBlock s 1 (blockInput t j b i)

def optScore : Option (List Rat) → Rat
  | some qs => blockScore qs
  | none => 0

def blockScoreVal (t j b i : Nat) : Rat :=
  optScore (blockRes t j b i)

def allSome {α : Type} (f : Nat → Option α) : Nat → Bool
  | 0 => true
  | b + 1 => match f b with
    | some _ => allSome f b
    | none => false

theorem allSome_iff {α : Type} (f : Nat → Option α) (m : Nat) :
    allSome f m = true ↔ ∀ b < m, (f b).isSome = true := by
  induction m with
  | zero => simp [allSome]
  | succ m ih =>
    simp only [allSome]
    cases hb : f m with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro h; have := h m (by omega); rw [hb] at this; cases this
    | some _ =>
      rw [ih]
      constructor
      · intro h b hbm
        by_cases he : b = m
        · subst he; rw [hb]; rfl
        · exact h b (by omega)
      · intro h b hbm
        exact h b (by omega)

def familyF (t N : Nat) (j i : Nat) : Nat :=
  if i < N ∧ allSome (fun b => blockRes t j b i) (51 * t) then 1 else 0

def totalScore (t j i : Nat) : Rat :=
  rtotal (fun b => blockScoreVal t j b i) (51 * t)

def familyH (t : Nat) (j i : Nat) : Int :=
  ((4 * ((Q t ^ 2 : Nat) : Rat)) * totalScore t j i).floor

theorem familyF_indicator (t N j : Nat) : IsIndicator (familyF t N j) := by
  intro i; unfold familyF; split <;> omega

theorem familyF_supported (t N j : Nat) : Supported N (familyF t N j) := by
  intro i hi; unfold familyF
  have h : ¬ (i < N ∧ allSome (fun b => blockRes t j b i) (51 * t) = true) := by omega
  simp [h]

theorem optScore_bounds_of_run {n : Nat} {p : Rat} {W : Nat → Rat}
    (hp : InStateI p) (hsome : (runBlock n p W).isSome = true) :
    0 ≤ optScore (runBlock n p W) ∧ optScore (runBlock n p W) < ((A_star ^ n : Nat) : Rat) := by
  generalize hres : runBlock n p W = r at hsome ⊢
  cases r with
  | none => cases hsome
  | some qs =>
    obtain ⟨hlen, hqs⟩ := runBlock_ok n p W qs hp hres
    have hsb := blockScore_bounds qs hqs
    rw [hlen] at hsb
    exact hsb

theorem familyH_range_gen (m Q2 As : Nat) (hm : 0 < m) (hQ2 : 0 < Q2)
    (score : Nat → Rat)
    (h0 : ∀ b < m, 0 ≤ score b)
    (hlt : ∀ b < m, score b < (As : Rat)) :
    0 ≤ (((4 * Q2 : Nat) : Rat) * rtotal score m).floor ∧
    (((4 * Q2 : Nat) : Rat) * rtotal score m).floor < ((4 * As * m * Q2 : Nat) : Int) * 1 := by
  have hsumLt : rtotal score m < (m : Rat) * (As : Rat) := by
    clear h0
    induction m with
    | zero => omega
    | succ k ihk =>
      simp only [rtotal]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [rtotal]
        have := hlt 0 (by omega); push_cast; grind
      · have h1 := ihk (by omega) (fun b hb => hlt b (by omega))
        have h2 := hlt k (by omega)
        push_cast; grind
  have hsum0 : 0 ≤ rtotal score m := by
    have hz : rtotal (fun _ => (0 : Rat)) m = 0 := by rw [rtotal_const]; simp
    rw [← hz]; exact rtotal_mono _ _ m h0
  have h4Q : (0 : Rat) < ((4 * Q2 : Nat) : Rat) := by
    have : 0 < 4 * Q2 := Nat.mul_pos (by decide) hQ2
    exact_mod_cast this
  have hprod0 : 0 ≤ ((4 * Q2 : Nat) : Rat) * rtotal score m := Rat.mul_nonneg (by grind) hsum0
  have hprodLt : ((4 * Q2 : Nat) : Rat) * rtotal score m < ((4 * As * m * Q2 : Nat) : Rat) := by
    have h1 := Rat.mul_lt_mul_of_pos_left hsumLt h4Q
    have hnat : (4 * Q2) * (m * As) = 4 * As * m * Q2 := by ac_rfl
    have heq : ((4 * Q2 : Nat) : Rat) * ((m : Rat) * (As : Rat)) = ((4 * As * m * Q2 : Nat) : Rat) := by
      rw [← hnat]; push_cast; rfl
    rw [← heq]; exact h1
  have hr := floor_range hprod0 hprodLt
  omega

theorem familyH_range (t N j i : Nat) (ht : 0 < t) (_hi : i < N)
    (hf : familyF t N j i = 1) :
    0 ≤ familyH t j i ∧ familyH t j i < ((J_budget * (51 * t) * Q t ^ 2 : Nat) : Int) * 1 := by
  have hall : allSome (fun b => blockRes t j b i) (51 * t) = true := by
    unfold familyF at hf
    split at hf
    · exact ‹i < N ∧ allSome (fun b => blockRes t j b i) (51 * t) = true›.2
    · omega
  have hblocks := (allSome_iff (fun b => blockRes t j b i) (51 * t)).mp hall
  have h1I : InStateI 1 := by unfold InStateI; grind
  have hgen := familyH_range_gen (51 * t) (Q t ^ 2) (A_star ^ s)
    (Nat.mul_pos (by decide) ht) (Nat.pow_pos (Nat.succ_pos _))
    (fun b => blockScoreVal t j b i)
    (fun b hb => (optScore_bounds_of_run h1I (hblocks b hb)).1)
    (fun b hb => (optScore_bounds_of_run h1I (hblocks b hb)).2)
  have hcast : (((4 * Q t ^ 2 : Nat) : Rat)) = 4 * ((Q t ^ 2 : Nat) : Rat) := by
    push_cast; rfl
  rw [hcast] at hgen
  exact hgen

end FoldChart
#print axioms FoldChart.J_budget_pos
#print axioms FoldChart.runBlock_ok
#print axioms FoldChart.familyH_range
