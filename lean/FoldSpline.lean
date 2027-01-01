module
public import FoldTableBridge

@[expose] public section
namespace FoldSpline
open FoldTable FoldTableOrd FoldChart FoldTableBridge

abbrev Eval := Rat → Nat → Rat
def X (k : Int) : Rat := (k : Rat)/(E_tick : Rat)
def Z (k : Int) : Rat := (k : Rat)/(V_unit : Rat)
def U (k : Int) : Rat := (k : Rat)/(2*(E_tick : Rat)*(V_unit : Rat))
theorem Xle {i j : Int} (h : i ≤ j) : X i ≤ X j := by
  have hh : (i : Rat) ≤ (j : Rat) := by exact_mod_cast h
  exact Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt (Rat.inv_pos.mpr E_tick_pos))
theorem Zle {i j : Int} (h : i ≤ j) : Z i ≤ Z j := by
  have hh : (i : Rat) ≤ (j : Rat) := by exact_mod_cast h
  exact Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt (Rat.inv_pos.mpr V_unit_pos))
theorem Xtest (x : Rat) (i : Int) : x * (E_tick:Rat) < (i:Rat) ↔ x < X i :=
  (Rat.lt_div_iff E_tick_pos).symm
theorem Ztop : Z V_unit = 1 := by unfold Z V_unit; grind
theorem Xstar : X p_star_tick = p_star := by decide +kernel
theorem Xmin : X x_min_tick = -11/20 := by decide +kernel

structure Valid (v : Eval) (k z u : Int) : Prop where
  anchor : v (X k) 1 = U u
  bounds : ∀ x, X k ≤ x → Z z ≤ v x 0 ∧ v x 0 ≤ 1
  high : ∀ x, X k ≤ x → p_star ≤ x → v x 0 = 1
  secant : ∀ x y, X k ≤ x → x ≤ y →
    v x 0 ≤ v y 0 ∧ v x 0 * (y-x) ≤ v y 1 - v x 1 ∧ v y 1 - v x 1 ≤ v y 0 * (y-x)

def glue (s : Seg) (v : Eval) : Eval := fun x n =>
  if x < X s.x1 then evalSegRat x n s else v x n

theorem splice {x y t a b c d l m r : Rat} (hxt : x ≤ t) (hty : t ≤ y)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : a*(t-x) ≤ m-l ∧ m-l ≤ b*(t-x))
    (h2 : c*(y-t) ≤ r-m ∧ r-m ≤ d*(y-t)) :
    a ≤ d ∧ a*(y-x) ≤ r-l ∧ r-l ≤ d*(y-x) := by
  have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hab hbc) (by grind : 0 ≤ y-t)
  have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hbc hcd) (by grind : 0 ≤ t-x)
  grind

theorem extend {v : Eval} {s : Seg} (hx : s.x0 < s.x1)
    (hz : s.z0 ≤ s.z1) (h0 : 0 < s.z0) (h1 : s.z1 ≤ V_unit)
    (hp : s.x1 ≤ p_star_tick ∨ s.z0 = V_unit)
    (tail : Valid v s.x1 s.z1 (s.s0.S1 + (s.x1-s.x0)*(s.z0+s.z1))) :
    Valid (glue s v) s.x0 s.z0 s.s0.S1 := by
  have hlt : X s.x0 < X s.x1 :=
    (Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hx : (s.x0 : Rat) < (s.x1 : Rat))
      (Rat.inv_pos.mpr E_tick_pos))
  have localB : ∀ x, X s.x0 ≤ x → x ≤ X s.x1 →
      Z s.z0 ≤ evalSegRat x 0 s ∧ evalSegRat x 0 s ≤ Z s.z1 := by
    intro x hl hu
    have l : (s.x0:Rat) ≤ x * (E_tick:Rat) := Rat.not_lt.mp (fun h => Rat.not_lt.mpr hl ((Xtest _ _).mp h))
    have u : x * (E_tick:Rat) ≤ (s.x1:Rat) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt E_tick_pos)
      unfold X at hm
      rwa [Rat.div_mul_cancel (Rat.ne_of_gt E_tick_pos)] at hm
    have h := evalSegRat_0_bounds hx h0 hz h1 l u
    exact ⟨h.1,h.2.1⟩
  have top := Zle h1
  rw [Ztop] at top
  constructor
  · unfold glue
    rw [ite_eq_left hlt]
    exact evalSegRat_1_left
  · intro x hl
    unfold glue
    split
    · rename_i h
      have b := localB x hl (Rat.le_of_lt h)
      exact ⟨b.1,Rat.le_trans b.2 top⟩
    · rename_i h
      have b := tail.bounds x (Rat.not_lt.mp h)
      exact ⟨Rat.le_trans (Zle hz) b.1,b.2⟩
  · intro x hl hp'
    unfold glue
    split
    · rename_i h
      have b := localB x hl (Rat.le_of_lt h)
      rcases hp with h1' | h1'
      · have h2 := Xle h1'
        rw [Xstar] at h2
        grind
      · have h2 := b.1
        rw [h1',Ztop] at h2
        exact Rat.le_antisymm (Rat.le_trans b.2 top) h2
    · rename_i h
      exact tail.high x (Rat.not_lt.mp h) hp'
  · intro x y hl hxy
    unfold glue
    by_cases h : x < X s.x1
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases hy : y < X s.x1
      · rw [ite_eq_left hy,ite_eq_left hy]
        exact ⟨evalSegRat_0_mono hx hz hxy, evalSegRat_1_antideriv hx hz hxy⟩
      · rw [ite_eq_right hy,ite_eq_right hy]
        have hty := Rat.not_lt.mp hy
        have hu := tail.secant _ y Rat.le_refl hty
        have ht := evalSegRat_1_antideriv hx hz (Rat.le_of_lt h)
        have eq : evalSegRat (X s.x1) 1 s = v (X s.x1) 1 := by
          rw [tail.anchor]; exact evalSegRat_1_right hx
        rw [eq] at ht
        exact splice (Rat.le_of_lt h) hty (evalSegRat_0_mono hx hz (Rat.le_of_lt h))
          (Rat.le_trans (localB _ (Rat.le_of_lt hlt) Rat.le_refl).2
            (tail.bounds _ Rat.le_refl).1) hu.1 ht hu.2
    · have hy := Rat.le_trans (Rat.not_lt.mp h) hxy
      simp only [ite_eq_right h,ite_eq_right (Rat.not_lt.mpr hy)]
      exact tail.secant x y (Rat.not_lt.mp h) hxy

def sectionEval (ss : List Seg) (e : Int) (d v : Eval) : Eval :=
  fun x n => if x < X e then evalInSegsRat x n (d x n) ss else v x n

theorem aligned (s : Seg) (ss : List Seg) (e : Int) (d v : Eval) (h : s.x1 ≤ e) :
    sectionEval (s::ss) e d v = glue s (sectionEval ss e d v) := by
  funext x n
  unfold sectionEval glue
  simp only [evalInSegsRat,Xtest]
  have := Xle h
  split <;> split <;> grind

theorem splitSome {α : Type} {p : Prop} [Decidable p] {a : Option α} {b : α}
    (h : (if p then a else none) = some b) : p ∧ a = some b := by
  split at h <;> simp_all

theorem segs (ss : List Seg) (d v : Eval) {a b u e f w : Int}
    (check : checkStructSegs a b u ss = some (e,f,w)) (hv : Valid v e f w) :
    a ≤ e ∧ Valid (sectionEval ss e d v) a b u := by
  induction ss generalizing a b u with
  | nil =>
    simp only [checkStructSegs,Option.some.injEq, Prod.mk.injEq] at check
    obtain ⟨rfl,rfl,rfl⟩ := check
    refine ⟨by omega,?_⟩
    constructor
    · simp only [sectionEval,ite_eq_right (Rat.not_lt.mpr (Rat.le_refl (a:=X a)))]
      exact hv.anchor
    · intro x hl; simp only [sectionEval,ite_eq_right (Rat.not_lt.mpr hl)]; exact hv.bounds x hl
    · intro x hl; simp only [sectionEval,ite_eq_right (Rat.not_lt.mpr hl)]; exact hv.high x hl
    · intro x y hl hxy
      simp only [sectionEval,ite_eq_right (Rat.not_lt.mpr hl),ite_eq_right (Rat.not_lt.mpr (Rat.le_trans hl hxy))]
      exact hv.secant x y hl hxy
  | cons s rest ih =>
    rcases s with ⟨x,y,z,t,⟨s1,s2,s3⟩⟩
    rw [checkStructSegs] at check
    obtain ⟨h,hrec⟩ := splitSome check
    clear check
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at h
      have ha : x = a := by grind
      have hb : z = b := by grind
      have hu : s1 = u := by grind
      subst a; subst b; subst u
      have hxy : x ≤ y := by grind
      have hzt : z ≤ t := by grind
      have h0 : 0 < z := by grind
      have h1 : t ≤ V_unit := by grind
      obtain ⟨hy,tail⟩ := ih hrec
      refine ⟨by omega,?_⟩
      rw [aligned _ _ _ _ _ hy]
      by_cases hlt : x < y
      · have hp : y ≤ p_star_tick ∨ z = V_unit := by grind
        exact extend (s := ⟨x,y,z,t,⟨s1,s2,s3⟩⟩) hlt hzt h0 h1 hp tail
      · have heq : x = y := by omega
        subst y
        simp only [Int.sub_self,Int.zero_mul,Int.add_zero] at tail
        constructor
        · simp only [glue,ite_eq_right (Rat.not_lt.mpr (Rat.le_refl (a:=X x)))]
          exact tail.anchor
        · intro r hr
          simp only [glue,ite_eq_right (Rat.not_lt.mpr hr)]
          have hb := tail.bounds r hr
          exact ⟨Rat.le_trans (Zle hzt) hb.1,hb.2⟩
        · intro r hr
          simp only [glue,ite_eq_right (Rat.not_lt.mpr hr)]
          exact tail.high r hr
        · intro r q hr hq
          simp only [glue,ite_eq_right (Rat.not_lt.mpr hr),ite_eq_right (Rat.not_lt.mpr (Rat.le_trans hr hq))]
          exact tail.secant r q hr hq

def blocksEval (bb : List SegBlock) (d : Eval) : Eval :=
  fun x n => evalInBlocksRat x n (d x n) bb

theorem blocks (bb : List SegBlock) (d : Eval) {a b u e f w : Int}
    (check : checkStructBlocks a b u bb = some (e,f,w)) (hv : Valid d e f w) :
    Valid (blocksEval bb d) a b u := by
  induction bb generalizing a b u with
  | nil =>
    simp only [checkStructBlocks,Option.some.injEq,Prod.mk.injEq] at check
    obtain ⟨rfl,rfl,rfl⟩ := check
    exact hv
  | cons blk rest ih =>
    rw [checkStructBlocks] at check
    cases h : checkStructSegs a b u blk.segs with
    | none => rw [h] at check; contradiction
    | some r =>
      rcases r with ⟨i,j,k⟩
      rw [h] at check
      dsimp only at check
      split at check
      · rename_i hi
        have he : i = blk.xMax := of_decide_eq_true hi
        subst i
        have eq : blocksEval (blk::rest) d = sectionEval blk.segs blk.xMax d (blocksEval rest d) := by
          funext x n; unfold blocksEval sectionEval; simp only [evalInBlocksRat, Xtest]
        rw [eq]
        exact (segs _ _ _ h (ih check)).2
      · contradiction

def finalEval (e f : Int) (s : FoldPrimitive.Prefix) : Eval :=
  fun x n => evalSegRat x n ⟨e,e+1,f,f,s⟩

theorem final_valid (e : Int) (s : FoldPrimitive.Prefix) :
    Valid (finalEval e V_unit s) e V_unit s.S1 := by
  have top (x : Rat) : finalEval e V_unit s x 0 = 1 := by
    simp only [finalEval,evalSegRat,show (0 == 0) = true from rfl,↓reduceIte,Int.sub_self,
      Rat.intCast_zero,Rat.zero_mul,Rat.div_def,Rat.add_zero,ite_self]
    exact Ztop
  constructor
  · exact evalSegRat_1_left
  · intro x _; rw [top,Ztop]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  · intro x _ _; exact top x
  · intro x y _ hxy
    rw [top,top]
    have h := evalSegRat_1_trapezoid (x:=x) (y:=y) (seg:=⟨e,e+1,V_unit,V_unit,s⟩) (by dsimp; omega)
    change finalEval e V_unit s y 1 - finalEval e V_unit s x 1 =
        (y-x) * (finalEval e V_unit s x 0 + finalEval e V_unit s y 0) / 2 at h
    rw [top,top] at h
    grind

abbrev Built := List SegBlock × Int × Int × FoldPrimitive.Prefix
def check (data : Built) : Bool :=
  match data with
  | (blks,fx,fz,fs) =>
    match checkStructBlocks x_min_tick 11958508214 0 blks with
    | none => false
    | some (ex,ez,es1) =>
      decide (ex = fx) && decide (fx = E_tick) &&
      decide (ez = fz) && decide (fz = V_unit) && decide (es1 = fs.S1)

def model (data : Built) : Eval :=
  match data with
  | (bb,e,f,s) => blocksEval bb (finalEval e f s)

theorem certified (data : Built) (hc : check data = true) :
    Valid (model data) x_min_tick 11958508214 0 := by
  rcases data with ⟨bb,e,f,s⟩
  unfold check at hc
  dsimp only at hc
  cases h : checkStructBlocks x_min_tick 11958508214 0 bb with
  | none => rw [h] at hc; contradiction
  | some r =>
    rcases r with ⟨i,j,k⟩
    rw [h] at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨rfl,he⟩,rfl⟩,hf⟩,rfl⟩ := hc
    subst j
    exact blocks _ _ h (final_valid _ _)

theorem spline : Valid evalRawRat x_min_tick 11958508214 0 :=
  certified buildBlocks knot_struct_ok

theorem P_rat_bounds {x : Rat} (h : -11/20 ≤ x) : 0 < P_rat x ∧ P_rat x ≤ 1 := by
  rw [← Xmin] at h
  have b := spline.bounds x h
  have trans {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind
  exact ⟨trans (by decide +kernel : 0 < Z 11958508214) b.1,b.2⟩

theorem P_rat_one_of_ge_p_star {x : Rat} (h : p_star ≤ x) : P_rat x = 1 :=
  spline.high x (Rat.le_trans (by decide +kernel : X x_min_tick ≤ p_star) h) h

theorem P_rat_mono {x y : Rat} (h : -11/20 ≤ x) (hxy : x ≤ y) : P_rat x ≤ P_rat y := by
  rw [← Xmin] at h
  exact (spline.secant x y h hxy).1

theorem U1_rat_antideriv {x y : Rat} (h : -11/20 ≤ x) (hxy : x ≤ y) :
    P_rat x * (y-x) ≤ U1_rat y - U1_rat x ∧ U1_rat y - U1_rat x ≤ P_rat y * (y-x) := by
  rw [← Xmin] at h
  have eq (a b c : Rat) : a-c-(b-c) = a-b := by grind
  unfold U1_rat
  rw [eq]
  exact (spline.secant x y h hxy).2

end FoldSpline
#print axioms FoldSpline.spline
#print axioms FoldSpline.P_rat_bounds
#print axioms FoldSpline.P_rat_one_of_ge_p_star
#print axioms FoldSpline.P_rat_mono
#print axioms FoldSpline.U1_rat_antideriv
