module
public import FoldCell

@[expose] public section
namespace FoldProbe
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup FoldChart FoldCell

variable {a b : Q} {x y : Rat}
theorem Represents.plus (ha : Represents a x) (hb : Represents b y) :
    Represents (rAdd a b) (x+y) :=
  ⟨Int.mul_pos ha.1 hb.1, by rw [toRat_rAdd (Int.ne_of_gt ha.1) (Int.ne_of_gt hb.1),ha.2,hb.2]⟩
theorem Represents.sub (ha : Represents a x) (hb : Represents b y) :
    Represents (rSub a b) (x-y) :=
  ⟨Int.mul_pos ha.1 hb.1, by rw [toRat_rSub (Int.ne_of_gt ha.1) (Int.ne_of_gt hb.1),ha.2,hb.2]⟩
theorem Represents.mul (ha : Represents a x) (hb : Represents b y) :
    Represents (rMul a b) (x*y) :=
  ⟨Int.mul_pos ha.1 hb.1, by rw [toRat_rMul (Int.ne_of_gt ha.1) (Int.ne_of_gt hb.1),ha.2,hb.2]⟩
theorem Represents.lt (ha : Represents a x) (hb : Represents b y) (h : rLt a b = true) :
    x < y := by
  rw [← ha.2, ← hb.2]; exact (toRat_rLt ha.1 hb.1).mp h

theorem va {tr : SegTree} {v : Eval} (h : Correct tr v) (r : Reg) (i t : Int)
    (he : (probeA tr r i t).1 = true) :
    let q := probeA tr r i t
    let z := A r (match r with | .neg => X i | _ => X t)
    Represents q.2.1 (v z 0) ∧ Represents q.2.2 (v z 1) := by
  cases r <;> simp only [probeA,A] at *
  · have eq : 2/3 + 19/16 * X i = point (57*i+32*E_tick) (48*E_tick) := by
      unfold X point E_tick; push_cast; grind
    rw [eq]; exact h _ _ he
  · have eq : 2/3 - 19/8 * X t = point (16*E_tick-57*t) (24*E_tick) := by
      unfold X point E_tick; push_cast; grind
    rw [eq]; exact h _ _ he
  · have eq : 2/3 - 19/8 * X t = point (16*E_tick-57*t) (24*E_tick) := by
      unfold X point E_tick; push_cast; grind
    rw [eq]; exact h _ _ he
  · rw [show (-1/3:Rat) = point (-1) 3 by decide +kernel]; exact h _ _ he

theorem vw {tr : SegTree} {v : Eval} (h : Correct tr v) (r : Reg) (t : Int)
    (he : (probeW tr r t).1 = true) :
    Represents (probeW tr r t).2.2 (v (W r (X t)) 1) := by
  have e1 : -1/3 - X t/6 = point (-t-2*E_tick) (6*E_tick) := by
    unfold X point E_tick; push_cast; grind
  have e2 : 19/16 * X t - 5/6 = point (57*t-40*E_tick) (48*E_tick) := by
    unfold X point E_tick; push_cast; grind
  cases r <;> simp only [probeW,W,e1,e2] at he ⊢
  all_goals try rw [show (-1/3:Rat) = point (-1) 3 by decide +kernel]
  all_goals exact (h _ _ he).2

theorem val_spec {tr : SegTree} {v : Eval} {vc : Q} (h : Correct tr v)
    (hv : Represents vc (v (2/3) 1)) (r : Reg) (i t : Int)
    (ha : (probeA tr r i t).1 = true) (hw : (probeW tr r t).1 = true) :
    Represents (value r i t vc (probeA tr r i t).2.1 (probeA tr r i t).2.2 (probeW tr r t).2.2)
      (L v r (X i) (X t)) := by
  have h₁ := va h r i t ha
  have h₂ := vw h r t hw
  have half : Represents (1,2) (1/2) := ⟨by decide +kernel, by decide +kernel⟩
  have quart : Represents (1,4) (1/4) := ⟨by decide +kernel, by decide +kernel⟩
  have three : Represents (3,1) 3 := ⟨by decide +kernel, by decide +kernel⟩
  have delta : Represents (19*(t-i),32*E_tick) (19/32*(X t-X i)) := by
    refine ⟨by dsimp only; decide +kernel,?_⟩
    unfold toRat X E_tick; dsimp only; push_cast; grind
  cases r
  · have hn := (half.mul (h₁.2.sub h₂)).plus (delta.mul h₁.1)
    unfold value L
    dsimp only at hn ⊢
    exact ⟨hn.1, hn.2.trans (by grind)⟩
  all_goals
    have hp := (quart.mul ((three.mul hv).sub h₁.2)).sub (half.mul h₂)
    unfold value L
    dsimp only at hp ⊢
    exact ⟨hp.1, hp.2.trans (by grind)⟩

def Pass (v : Eval) (r : Reg) (i t z : Int) :=
  (1:Rat)/1000000 < L v r (X i) (X t) - lam*Z z

theorem end_spec {tr : SegTree} {v : Eval} {vc : Q} (h : Correct tr v)
    (hv : Represents vc (v (2/3) 1)) (r : Reg) (i t z : Int)
    (hc : atEnd tr vc r i t z = true) : Pass v r i t z := by
  simp only [atEnd,Bool.and_eq_true] at hc
  have margin : Represents (1,1000000) (1/1000000) := ⟨by decide +kernel,by decide +kernel⟩
  have yy : Represents (3629*z,6250*V_unit) (lam * Z z) := by
    refine ⟨by dsimp only; decide +kernel,?_⟩
    unfold toRat lam Z V_unit; dsimp only; push_cast; grind
  exact margin.lt ((val_spec h hv r i t hc.1.1 hc.1.2).sub yy) hc.2

def Endpoints (v : Eval) (s : Seg) := ∃ r, allowed r s.x0 s.x1 ∧
  Pass v r s.x0 s.x0 s.z0 ∧ Pass v r s.x0 s.x1 s.z1

theorem sound {bs : List SegBlock} {v : Eval} (hc : Cover bs x_min_tick E_tick v)
    (h : allCells bs = true) (s : Seg) (hs : Has bs s) (hl : s.x0 < p_star_tick) :
    Endpoints v s := by
  let tr := buildSegTree bs dummy
  let vc := (probe tr 2 3).2.2
  have ht := probe_spec hc
  simp only [allCells,Bool.and_eq_true,List.all_eq_true] at h
  have hv : Represents vc (v (2/3) 1) := by
    rw [show (2/3:Rat) = point 2 3 by decide +kernel]; exact (ht 2 3 h.1).2
  have lift (r : Reg) (hr : allowed r s.x0 s.x1) (he : ends tr vc r s = true) : Endpoints v s := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp he
    exact ⟨r,hr,end_spec ht hv r _ _ _ h1,end_spec ht hv r _ _ _ h2⟩
  obtain ⟨b,hb,hm⟩ := hs
  have hh := h.2 b hb s hm
  unfold cell at hh
  split at hh
  · rename_i hx; have := of_decide_eq_true hx; omega
  · split at hh
    · rename_i _ hneg; exact lift .neg (show s.x1 ≤ 0 from of_decide_eq_true hneg) hh
    · split at hh
      · rename_i _ _ hle; simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
        exact lift .first ⟨hh.1, of_decide_eq_true hle⟩ hh.2
      · split at hh
        · rename_i _ _ _ hle; simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
          exact lift .second ⟨hh.1, of_decide_eq_true hle⟩ hh.2
        · simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
          exact lift .flat hh.1 hh.2

end FoldProbe
#print axioms FoldProbe.sound
