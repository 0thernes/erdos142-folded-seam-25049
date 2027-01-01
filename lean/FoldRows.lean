module
public import FoldMass

@[expose] public section
namespace FoldRows
open FoldChart FoldMass

def safe (P : Rat → Rat) (z : Rat) := if returnOk 4 z then P z else 0

def ord (P : Rat → Rat) (M C y : Rat) : Rat :=
  let q := liftFrom M y
  if decide (M+eta < q ∧ q < min (M+1/2) C - eta) then safe P (ZL q)
  else if decide (M+1/2+eta < q ∧ q < C-eta) then safe P (ZH q)
  else 0

def restricted (P : Rat → Rat) (q y : Rat) : Rat :=
  let lo := j_c - 2*g_c*(q-3/4)
  let t := liftFrom lo y
  if decide (lo+eta < t ∧ t < H_c-2*b_c*(q-3/4)-eta) then safe P (ZL t) else 0

def angle (r y : Rat) := liftFrom 0 (seamC r - (-2*y + 1/2 + beta1*(2/3-4*r)))
def lowM (r u : Rat) := max (m_floor (seamX0 r u)) (m_floor (seamX1 u))
def lowC (r y u : Rat) := if isSheetZero r y u then C_cap (seamX0 r u) else C_cap (seamX1 u)
def sheet (r y u : Rat) := if isSheetZero r y u then decide (u < P_star-eta ∨ P_star+eta < u)
                          else decide (u < P_star-eta)
def angular (D : Rat → Rat → Rat) (q y : Rat) : Rat :=
  let r := q-1/2
  let u := angle r y
  if decide (eta < u ∧ u < seamL r-eta) then D (lowM r u) (lowC r y u)
  else if decide (seamL r+eta < u ∧ u < seamU r-eta) then
    if sheet r y u then D (m_floor (seamY r u)) (C_cap (seamY r u)) else 0
  else 0

def enlarged (P R S : Rat → Rat) (y : Rat) : Rat :=
  let q := liftFrom (-d1) y
  if decide (-d1+eta < q ∧ q < 486/1000-eta) then safe P (ZL q)
  else if decide (486/1000+eta < q ∧ q < 522/1000-eta) then S q
  else if decide (522/1000+eta < q ∧ q < 736/1000-eta) then safe P (ZH q)
  else if decide (736/1000+eta < q ∧ q < 754/1000-eta) then R q
  else 0

/-- Only one-digit inequalities. R and S refer to an already consumed outer digit.
D is a lower bound at a forced ordinary row. All are in units of the remaining depth. -/
structure Rows (P : Rat → Rat) (D : Rat → Rat → Rat) (R S : Rat → Rat) : Prop where
  bound : ∀ p, InStateI p → P p ≤ 1
  start : P 1 = 1
  ordinary : ∀ p, InStateI p → p < p_star → Row (ord P (m_floor p) (C_cap p)) (P p)
  forced : ∀ M C, -1/12 ≤ M → M ≤ 11/240 → C ≤ 3/4 → Row (ord P M C) (D M C)
  restrict : ∀ q, 736/1000+eta < q ∧ q < 754/1000-eta → Row (restricted P q) (R q)
  seam : ∀ q, 486/1000+eta < q ∧ q < 522/1000-eta → Row (angular D q) (S q)
  large : Row (enlarged P R S) 1

variable {P R S : Rat → Rat} {D : Rat → Rat → Rat}

theorem safe_good {n : Nat} {z : Rat} {f : Test} (g : Good n f (P z)) :
    Good n (fun W => if returnOk n z then f W else none) (safe P z) := by
  unfold safe
  by_cases h : returnOk 4 z = true
  · rw [ite_eq_left h]
    have ok : returnOk n z = true := by unfold returnOk at *; split <;> simp_all
    simpa only [ok, ↓reduceIte] using g
  · rw [ite_eq_right h]; exact FoldMass.zero _ _

def ordTest (n : Nat) (M C y : Rat) (T : StreamR) :=
  let q := liftFrom M y
  if decide (M+eta < q ∧ q < min (M+1/2) C - eta) then
    if returnOk n (ZL q) then (runBlock n (ZL q) (tailL (ZL q) T)).map (q :: ·) else none
  else if decide (M+1/2+eta < q ∧ q < C-eta) then
    if returnOk n (ZH q) then (runBlock n (ZH q) (tailH (ZH q) T)).map (q :: ·) else none
  else none

theorem ordinary_good {n : Nat} {M C w : Rat}
    (hM : -1/12 ≤ M) (hm : M ≤ 11/240) (hc : C ≤ 3/4)
    (ih : ∀ z, InStateI z → Good n (runBlock n z) (P z))
    (r : Row (ord P M C) w) :
    Good (n+1) (fun W => stepOrd M C W true n (runBlock n)) w := by
  apply step (ordTest n M C) (ord P M C) _ r
  intro y
  unfold ordTest ord
  dsimp only
  split
  · rename_i h
    have hz := (ord_L_range hM hm hc (of_decide_eq_true h)).2
    exact safe_good (P := P) (((ih _ hz).left _).map _)
  · split
    · rename_i _ h
      have hz := (ord_H_range hM hc (of_decide_eq_true h)).2
      exact safe_good (P := P) (((ih _ hz).right _).map _)
    · exact FoldMass.zero _ _

def restrictTest (n : Nat) (q y : Rat) (T : StreamR) :=
  let lo := j_c - 2*g_c*(q-3/4)
  let t := liftFrom lo y
  if decide (lo+eta < t ∧ t < H_c-2*b_c*(q-3/4)-eta) then
    if returnOk n (ZL t) then (runBlock n (ZL t) (tailL (ZL t) T)).map (fun tl => q :: t :: tl)
    else none
  else none

theorem restrict_good (c : Rows P D R S) {n : Nat} {q : Rat}
    (hq : 736/1000+eta < q ∧ q < 754/1000-eta)
    (ih : ∀ z, InStateI z → Good n (runBlock n z) (P z)) :
    Good (n+1) (fun W => restrictTest n q (W 0) (shift1 W)) (R q) := by
  apply step _ _ _ (c.restrict q hq)
  intro y
  unfold restrictTest restricted
  dsimp only
  split
  · rename_i h
    have hz := (restricted_range hq (of_decide_eq_true h)).2.2
    exact safe_good (P := P) (((ih _ hz).left _).map _)
  · exact FoldMass.zero _ _

def lowTail (r u : Rat) (T : StreamR) : StreamR :=
  fun i => T i + beta (i+1) * (2/3+2*r) + beta i * seamXD r u
def highTail (r u : Rat) (T : StreamR) : StreamR :=
  fun i => -2*T i + 1/2 + beta (i+1) * (2/3-4*r) + beta i * seamYV r u

theorem good_low {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (r u : Rat) :
    Good n (fun T => f (lowTail r u T)) w := by
  unfold lowTail
  simpa only [Rat.add_assoc] using
    h.translate (fun i => beta (i+1) * (2/3+2*r) + beta i * seamXD r u)

theorem good_high {n : Nat} {f : Test} {w : Rat} (h : Good n f w) (r u : Rat) :
    Good n (fun T => f (highTail r u T)) w := by
  unfold highTail
  simpa only [Rat.add_assoc] using
    h.reflect (fun i => 1/2 + beta (i+1) * (2/3-4*r) + beta i * seamYV r u)

def angularTest (n : Nat) (q y : Rat) (T : StreamR) :=
  let r := q-1/2
  let u := angle r y
  if decide (eta < u ∧ u < seamL r-eta) then
    (stepOrd (lowM r u) (lowC r y u) (lowTail r u T) true n (runBlock n)).map (fun tl => q :: u :: tl)
  else if decide (seamL r+eta < u ∧ u < seamU r-eta) then
    if sheet r y u then
      (stepOrd (m_floor (seamY r u)) (C_cap (seamY r u)) (highTail r u T)
        true n (runBlock n)).map (fun tl => q :: u :: tl)
    else none
  else none

theorem angular_good (c : Rows P D R S) {n : Nat} {q : Rat}
    (hq : 486/1000+eta < q ∧ q < 522/1000-eta)
    (ih : ∀ z, InStateI z → Good n (runBlock n z) (P z)) :
    Good (n+2) (fun W => angularTest n q (W 0) (shift1 W)) (S q) := by
  apply step _ _ _ (c.seam q hq)
  intro y
  unfold angularTest angular
  dsimp only
  split
  · rename_i h
    obtain ⟨_,_,hl,hu⟩ := seam_low_range hq (of_decide_eq_true h)
    have hc : lowC (q-1/2) y (angle (q-1/2) y) ≤ 3/4 := by unfold lowC; split <;> exact C_cap_le _
    have g := ordinary_good hl hu hc ih (c.forced _ _ hl hu hc)
    exact (good_low g (q-1/2) (angle (q-1/2) y)).map _
  · split
    · rename_i _ h
      split
      · have hy := (seam_high_range hq (of_decide_eq_true h)).2.2
        have hl := m_floor_ge hy
        have hu := m_floor_le hy
        have hc := C_cap_le (seamY (q-1/2) (angle (q-1/2) y))
        have g := ordinary_good hl hu hc ih (c.forced _ _ hl hu hc)
        exact (good_high g (q-1/2) (angle (q-1/2) y)).map _
      · exact FoldMass.zero _ _
    · exact FoldMass.zero _ _

def bigTest (n : Nat) (y : Rat) (T : StreamR) :=
  let q := liftFrom (-d1) y
  if decide (-d1+eta < q ∧ q < 486/1000-eta) then
    if returnOk (n+3) (ZL q) then
      (runBlock (n+3) (ZL q) (tailL (ZL q) T)).map (q :: ·)
    else none
  else if decide (486/1000+eta < q ∧ q < 522/1000-eta) then
    angularTest (n+1) q (T 0) (shift1 T)
  else if decide (522/1000+eta < q ∧ q < 736/1000-eta) then
    if returnOk (n+3) (ZH q) then
      (runBlock (n+3) (ZH q) (tailH (ZH q) T)).map (q :: ·)
    else none
  else if decide (736/1000+eta < q ∧ q < 754/1000-eta) then
    let W := tailH (ZH q) T
    restrictTest (n+2) q (W 0) (shift1 W)
  else none

theorem large_good (c : Rows P D R S) {n : Nat}
    (ih : ∀ k, k < n+4 → 0 < k → ∀ z, InStateI z → Good k (runBlock k z) (P z)) :
    Good (n+4) (fun W => bigTest n (W 0) (shift1 W)) 1 := by
  apply step _ _ _ c.large
  intro y
  unfold bigTest enlarged
  dsimp only
  split
  · rename_i h
    have hz := (directL_range (of_decide_eq_true h)).2
    exact safe_good (P := P) (((ih (n+3) (by omega) (by omega) _ hz).left _).map _)
  · split
    · rename_i _ h
      exact angular_good c (of_decide_eq_true h) (ih (n+1) (by omega) (by omega))
    · split
      · rename_i _ _ h
        have hz := (ordH_enlarged_range (of_decide_eq_true h)).2
        exact safe_good (P := P) (((ih (n+3) (by omega) (by omega) _ hz).right _).map _)
      · split
        · rename_i _ _ _ h
          exact (restrict_good c (of_decide_eq_true h) (ih (n+2) (by omega) (by omega))).right _
        · exact FoldMass.zero _ _

theorem depth (c : Rows P D R S)
    (base : ∀ k, k ≤ 3 → 0 < k → ∀ z, InStateI z → Good k (runBlock k z) 1)
    (n : Nat) (hn : 0 < n) (p : Rat) (hp : InStateI p) :
    Good n (runBlock n p) (P p) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 | 2 | 3 => exact (base _ (by omega) hn _ hp).mono (c.bound p hp)
    | m+4 =>
      have e : runBlock (m+4) p =
          if decide (p < p_star) then
            (fun W => stepOrd (m_floor p) (C_cap p) W true (m+3) (runBlock (m+3)))
          else (fun W => bigTest m (W 0) (shift1 W)) := by
        funext W
        rw [runBlock]
        split <;> rfl
      rw [e]
      split
      · rename_i h
        exact ordinary_good (m_floor_ge hp) (m_floor_le hp) (C_cap_le _)
          (ih (m+3) (by omega) (by omega)) (c.ordinary p hp (of_decide_eq_true h))
      · exact (large_good c ih).mono (c.bound p hp)

end FoldRows
#print axioms FoldRows.depth
#print axioms FoldRows.ordinary_good
#print axioms FoldRows.angular_good
#print axioms FoldRows.restrict_good
