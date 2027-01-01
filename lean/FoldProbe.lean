module
public import FoldLookup

@[expose] public section
namespace FoldProbe
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup

theorem search_member {α : Type} (key : α → Int) (d : α) (n t : Int) (k : Nat) (xs : List α) :
    let r := lookupBTree n t (listToBTree key d k xs)
    r = d ∨ r ∈ xs := by
  induction k generalizing xs with
  | zero =>
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩ <;> simp [listToBTree,lookupBTree]
  | succ k ih =>
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩
    · simp [listToBTree,lookupBTree]
    · simp [listToBTree,lookupBTree]
    · simp only [listToBTree,lookupBTree]
      split <;> split
      all_goals first
        | exact (ih ((x::y::ys).take ((x::y::ys).length/2))).imp_right (fun h => List.mem_of_mem_take h)
        | exact (ih ((x::y::ys).drop ((x::y::ys).length/2))).imp_right (fun h => List.mem_of_mem_drop h)

theorem strip (n t : Int) (tr : BTree (Int × BTree Seg)) :
    lookupBTree n t (stripTree tr) = (lookupBTree n t tr).2 := by
  induction tr with
  | leaf => rfl
  | node x a b ih₁ ih₂ =>
    rw [stripTree,lookupBTree,lookupBTree]
    split <;> assumption

def dummy : Seg := ⟨0,0,0,0,⟨0,0,0⟩⟩
def findSeg (tr : SegTree) (n t : Int) : Seg := lookupBTree n t (lookupBTree n t tr)

theorem find_mem (bs : List SegBlock) (n t : Int) :
    let s := findSeg (buildSegTree bs dummy) n t
    s = dummy ∨ Has bs s := by
  unfold findSeg buildSegTree
  dsimp only
  rw [strip]
  let f := fun b : SegBlock => (b.xMax,listToBTree (fun s => s.x1) dummy 8 b.segs)
  let d : Int × BTree Seg := (dummy.x1,.leaf dummy.x1 dummy)
  have hh := search_member (fun p => p.1) d n t 7 (bs.map f)
  dsimp only at hh
  rcases hh with he|hm
  · rw [he]; exact Or.inl rfl
  · obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    rw [← he]
    exact (search_member (fun s => s.x1) dummy n t 8 b.segs).imp_right (fun h => ⟨b,hb,h⟩)

def fits (s : Seg) (n d : Int) : Bool :=
  decide (0 < d) && decide (s.x0*d ≤ n*E_tick) && decide (n*E_tick < s.x1*d)

def point (n d : Int) : Rat := (n : Rat)/(d : Rat)

theorem fits_spec {s : Seg} {n d : Int} (h : fits s n d = true) :
    0 < d ∧ s.x0 < s.x1 ∧ Fits s (point n d) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hl⟩,hu⟩ := h
  have hx : s.x0 < s.x1 := (Int.mul_lt_mul_right hd).mp (Int.lt_of_le_of_lt hl hu)
  have hr : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  refine ⟨hd,hx,?_⟩
  unfold Fits X point
  constructor
  · rw [← Rat.not_lt, Rat.div_lt_iff hr, Rat.div_def (s.x0:Rat),
      show (s.x0:Rat) * (E_tick:Rat)⁻¹ * (d:Rat) = ((s.x0:Rat)*(d:Rat))/(E_tick:Rat) by grind,
      Rat.lt_div_iff E_tick_pos, Rat.not_lt]
    exact_mod_cast hl
  · rw [Rat.div_lt_iff hr, Rat.div_def (s.x1:Rat),
      show (s.x1:Rat) * (E_tick:Rat)⁻¹ * (d:Rat) = ((s.x1:Rat)*(d:Rat))/(E_tick:Rat) by grind,
      Rat.lt_div_iff E_tick_pos]
    exact_mod_cast hu

def Represents (a : Q) (x : Rat) : Prop := 0 < a.2 ∧ toRat a = x

def probe (tr : SegTree) (n d : Int) : Bool × Q × Q :=
  let s := findSeg tr n d
  (fits s n d,evalSeg0 n d s,evalSeg1 n d s)

def Correct (tr : SegTree) (v : Eval) : Prop := ∀ n d,
  (probe tr n d).1 = true →
  Represents (probe tr n d).2.1 (v (point n d) 0) ∧
  Represents (probe tr n d).2.2 (v (point n d) 1)

theorem probe_spec {bs : List SegBlock} {v : Eval} (hc : Cover bs x_min_tick E_tick v) :
    Correct (buildSegTree bs dummy) v := by
  intro n d h
  let s := findSeg (buildSegTree bs dummy) n d
  change fits s n d = true at h
  obtain ⟨hd,hx,hfit⟩ := fits_spec h
  have hm : Has bs s := by
    rcases find_mem bs n d with he|hm
    · change s = dummy at he
      rw [he] at hx; exact False.elim (Int.lt_irrefl _ hx)
    · exact hm
  have u := toRat_evalSeg0 (tn:=n) hd hx
  have w := toRat_evalSeg1 (tn:=n) hd hx
  exact ⟨⟨u.2,u.1.trans (hc.valid s hm _ hfit 0).symm⟩,
    ⟨w.2,w.1.trans (hc.valid s hm _ hfit 1).symm⟩⟩

end FoldProbe
#print axioms FoldProbe.probe_spec
