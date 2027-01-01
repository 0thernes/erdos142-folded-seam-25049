module
public import FoldSpline

@[expose] public section
namespace FoldLookup
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldChart

def Fits (s : Seg) (x : Rat) : Prop := X s.x0 ≤ x ∧ x < X s.x1
def Has (bs : List SegBlock) (s : Seg) := ∃ b ∈ bs, s ∈ b.segs
def Local (e : Eval) (s : Seg) := ∀ x, Fits s x → ∀ n, e x n = evalSegRat x n s

structure Span (ss : List Seg) (l r : Int) (v : Eval) : Prop where
  order : l ≤ r
  inside : ∀ s ∈ ss, l ≤ s.x0 ∧ s.x1 ≤ r
  valid : ∀ s ∈ ss, Local v s
  cover : ∀ x, X l ≤ x → x < X r → ∃ s ∈ ss, Fits s x

theorem spanSegs (ss : List Seg) (d v : Eval) {a b u e f w : Int}
    (check : checkStructSegs a b u ss = some (e,f,w)) :
    Span ss a e (sectionEval ss e d v) := by
  induction ss generalizing a b u with
  | nil =>
    simp only [checkStructSegs,Option.some.injEq, Prod.mk.injEq] at check
    obtain ⟨rfl,rfl,rfl⟩ := check
    exact ⟨by omega,by simp,by simp,fun x hx h => False.elim (Rat.not_lt.mpr hx h)⟩
  | cons s rest ih =>
    rcases s with ⟨x,y,z,t,⟨s1,s2,s3⟩⟩
    rw [checkStructSegs] at check
    obtain ⟨h,hrec⟩ := splitSome check
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have he : x = a := by grind
    subst a
    have hxy : x ≤ y := by grind
    have tail := ih hrec
    rw [aligned _ _ _ _ _ tail.order]
    constructor
    · exact Int.le_trans hxy tail.order
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|hmem
      · exact ⟨Int.le_refl _,tail.order⟩
      · have hb := tail.inside s hmem
        exact ⟨Int.le_trans hxy hb.1,hb.2⟩
    · intro s hs q hq n
      unfold glue
      rcases List.mem_cons.mp hs with rfl|hmem
      · exact ite_eq_left hq.2
      · have hle := Rat.le_trans (Xle (tail.inside _ hmem).1) hq.1
        rw [ite_eq_right (Rat.not_lt.mpr hle)]
        exact tail.valid s hmem q hq n
    · intro q hl hr
      by_cases hlt : q < X y
      · exact ⟨_,List.mem_cons_self,hl,hlt⟩
      · obtain ⟨s,hs,hq⟩ := tail.cover q (Rat.not_lt.mp hlt) hr
        exact ⟨s,List.mem_cons_of_mem _ hs,hq⟩

structure Cover (bs : List SegBlock) (l r : Int) (v : Eval) : Prop where
  inside : ∀ s, Has bs s → l ≤ s.x0 ∧ s.x1 ≤ r
  valid : ∀ s, Has bs s → Local v s
  cover : ∀ x, X l ≤ x → x < X r → ∃ s, Has bs s ∧ Fits s x

theorem spanBlocks (bs : List SegBlock) (d : Eval) {a b u e f w : Int}
    (check : checkStructBlocks a b u bs = some (e,f,w)) :
    Cover bs a e (blocksEval bs d) := by
  induction bs generalizing a b u with
  | nil =>
    simp only [checkStructBlocks,Option.some.injEq, Prod.mk.injEq] at check
    obtain ⟨rfl,rfl,rfl⟩ := check
    exact ⟨by simp [Has],by simp [Has],fun x hx h => False.elim (Rat.not_lt.mpr hx h)⟩
  | cons blk rest ih =>
    rw [checkStructBlocks] at check
    cases h : checkStructSegs a b u blk.segs with
    | none => rw [h] at check; contradiction
    | some r =>
      rcases r with ⟨i,j,k⟩
      rw [h] at check
      dsimp only at check
      obtain ⟨hi,hr⟩ := splitSome check
      have he : i = blk.xMax := of_decide_eq_true hi
      subst i
      have tail := ih hr
      have left := spanSegs _ d (blocksEval rest d) h
      have eq : blocksEval (blk::rest) d = sectionEval blk.segs blk.xMax d (blocksEval rest d) := by
        funext x n; unfold blocksEval sectionEval; simp only [evalInBlocksRat, Xtest]
      rw [eq]
      have hmax : blk.xMax ≤ e := by
        clear left tail
        have aux : ∀ (bs : List SegBlock) (a b u : Int),
            checkStructBlocks a b u bs = some (e,f,w) → a ≤ e := by
          intro bs
          induction bs with
          | nil => intro a b u hc; simp [checkStructBlocks] at hc; omega
          | cons B bs ih =>
            intro a b u hc
            rw [checkStructBlocks] at hc
            cases t : checkStructSegs a b u B.segs with
            | none => rw [t] at hc; contradiction
            | some r =>
              rcases r with ⟨x,y,z⟩
              rw [t] at hc
              dsimp only at hc
              obtain ⟨_,hrec⟩ := splitSome hc
              exact Int.le_trans (spanSegs _ d d t).order (ih _ _ _ hrec)
        exact aux _ _ _ _ hr
      constructor
      · rintro s ⟨b,hb,hs⟩
        rcases List.mem_cons.mp hb with rfl | hm
        · have hh := left.inside s hs
          exact ⟨hh.1,Int.le_trans hh.2 hmax⟩
        · have hh := tail.inside s ⟨b,hm,hs⟩
          exact ⟨Int.le_trans left.order hh.1,hh.2⟩
      · rintro s ⟨b,hb,hs⟩
        rcases List.mem_cons.mp hb with rfl | hm
        · exact left.valid s hs
        · intro x hx n
          have hh := tail.inside s ⟨b,hm,hs⟩
          have hl := Rat.le_trans (Xle hh.1) hx.1
          unfold sectionEval
          rw [ite_eq_right (Rat.not_lt.mpr hl)]
          exact tail.valid s ⟨b,hm,hs⟩ x hx n
      · intro q hl hu
        by_cases hq : q < X blk.xMax
        · obtain ⟨s,hs,hfit⟩ := left.cover q hl hq
          exact ⟨s,⟨blk,List.mem_cons_self,hs⟩,hfit⟩
        · obtain ⟨s,⟨b,hb,hs⟩,hfit⟩ := tail.cover q (Rat.not_lt.mp hq) hu
          exact ⟨s,⟨b,List.mem_cons_of_mem _ hb,hs⟩,hfit⟩

theorem checked (data : Built) (hc : check data = true) :
    Cover data.1 x_min_tick E_tick (model data) := by
  rcases data with ⟨bb,e,f,s⟩
  unfold check at hc; dsimp only at hc
  cases h : checkStructBlocks x_min_tick 11958508214 0 bb with
  | none => rw [h] at hc; contradiction
  | some r =>
    rcases r with ⟨i,j,k⟩
    rw [h] at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    have he : i = E_tick := by grind
    subst i; exact spanBlocks _ _ h

theorem lookup_cover : Cover buildBlocks.1 x_min_tick E_tick evalRawRat :=
  checked buildBlocks knot_struct_ok

end FoldLookup
#print axioms FoldLookup.lookup_cover
