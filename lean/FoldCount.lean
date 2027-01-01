module
public import FoldRows
public import FoldDiscrepancy

@[expose] public section
namespace FoldCount
open FoldChart FoldMass FoldRat FoldScale FoldProduct FoldRows FoldGridSum FoldDiscrepancy

theorem row_window {w d lo a b : Rat} (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b)
    (hd : 0 ≤ d) (h : (B:Rat)*lam*w ≤ d*((B:Rat)*(b-a)-2)) :
    Row (fun y => d * window a b (liftFrom lo y)) w := by
  intro c hc z
  rw [rtotal_mul_left]
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (interval _ _ _ ha hb hab c z hc) hd)

theorem last (p : Rat) : Good 1 (runBlock 1 p) 36 := by
  let f : Rat → Test := fun y _ =>
    let q := liftFrom (8/100) y
    if decide (8/100+eta < q ∧ q < 12/100-eta) then some [q] else none
  have hr : Row (fun y => 5000 * window (8/100+eta) (12/100-eta) (liftFrom (8/100) y)) 36 := by
    apply row_window <;> (try simp only [bval,eta,lam]) <;> grind
  have he : runBlock 1 p = fun W => f (W 0) (shift1 W) := by funext W; rw [runBlock]
  rw [he]
  apply step f _ _ hr
  intro y
  unfold f window
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left (of_decide_eq_true h), Rat.mul_one]
    exact done _
  · rename_i h
    rw [ite_eq_right (fun hh => h (decide_eq_true hh)), Rat.mul_zero]
    exact FoldMass.zero _ _

theorem cap_gap {p : Rat} (hp : InStateI p) : m_floor p + 11/100 ≤ min (m_floor p+1/2) (C_cap p) := by
  have hm := m_floor_le hp
  unfold InStateI at hp
  unfold C_cap b_c
  exact rat_le_min (by grind) (rat_le_min (by grind) (by grind))

def baseTest (n : Nat) (M C y : Rat) (T : StreamR) :=
  let q := liftFrom M y
  if decide (M+eta < q ∧ q < min (M+1/2) C - eta) then
    (runBlock n (ZL q) (tailL (ZL q) T)).map (q :: ·)
  else if decide (M+1/2+eta < q ∧ q < C-eta) then
    (runBlock n (ZH q) (tailH (ZH q) T)).map (q :: ·)
  else none

theorem base_step {n : Nat} {d w : Rat} (hd : 0 ≤ d)
    (margin : (B:Rat)*lam*w ≤ d*((B:Rat)*(11/100-2*eta)-2))
    (ih : ∀ z, InStateI z → Good n (runBlock n z) d)
    {p : Rat} (hp : InStateI p) :
    Good (n+1) (fun W => stepOrd (m_floor p) (C_cap p) W false n (runBlock n)) w := by
  let M := m_floor p
  let C := C_cap p
  have hr : Row (fun y => d * window (M+eta) (M+11/100-eta) (liftFrom M y)) w := by
    apply row_window _ _ _ hd
    · rw [show M+11/100-eta-(M+eta) = 11/100-2*eta by grind]; exact margin
    all_goals unfold eta; grind
  have he : (fun W => stepOrd M C W false n (runBlock n)) =
      (fun W => baseTest n M C (W 0) (shift1 W)) := by
    funext W
    simp only [stepOrd,baseTest,Bool.not_false,Bool.true_or,↓reduceIte]
  change Good (n+1) (fun W => stepOrd M C W false n (runBlock n)) w
  rw [he]
  apply step _ _ _ hr
  intro y
  unfold window
  split
  · rename_i h
    rw [Rat.mul_one]
    have hc : M+11/100 ≤ min (M+1/2) C := cap_gap hp
    have hl : M+eta < liftFrom M y ∧ liftFrom M y < min (M+1/2) C-eta := by grind
    have hz := (ord_L_range (m_floor_ge hp) (m_floor_le hp) (C_cap_le p) hl).2
    unfold baseTest
    dsimp only
    simp only [decide_eq_true hl, ↓reduceIte]
    exact ((ih _ hz).left _).map _
  · rw [Rat.mul_zero]
    exact FoldMass.zero _ _

theorem two (p : Rat) (hp : InStateI p) : Good 2 (runBlock 2 p) 6 := by
  have he : runBlock 2 p = fun W => stepOrd (m_floor p) (C_cap p) W false 1 (runBlock 1) := by
    funext W; rw [runBlock]
  rw [he]
  exact base_step (d:=36) (by grind) (by rw [bval]; unfold lam eta; grind) (fun z _ => last z) hp

theorem three (p : Rat) (hp : InStateI p) : Good 3 (runBlock 3 p) 1 := by
  have he : runBlock 3 p = fun W => stepOrd (m_floor p) (C_cap p) W false 2 (runBlock 2) := by
    funext W; rw [runBlock]
  rw [he]
  exact base_step (d:=6) (by grind) (by rw [bval]; unfold lam eta; grind) two hp

theorem initial (k : Nat) (hk : k ≤ 3) (hk' : 0 < k) (z : Rat) (hz : InStateI z) :
    Good k (runBlock k z) 1 := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl
  · exact (last z).mono (by grind)
  · exact (two z hz).mono (by grind)
  · exact three z hz

variable {P R S : Rat → Rat} {D : Rat → Rat → Rat}
theorem block (c : Rows P D R S) : Single := by
  have h := depth c initial s (by decide) 1 (by unfold InStateI; grind)
  rw [c.start] at h
  exact good_single h

theorem family_hits (c : Rows P D R S) (t N i : Nat) (hi : i < N) :
    B^(s*(51*t)) * (3629^s)^(51*t) ≤
      IntervalCut.total (fun j => familyF t N j i) (B^(s*(51*t))) * (5000*6250^s)^(51*t) :=
  FoldProduct.family_hits (block c) t N i hi

end FoldCount
#print axioms FoldCount.initial
#print axioms FoldCount.block
#print axioms FoldCount.family_hits
