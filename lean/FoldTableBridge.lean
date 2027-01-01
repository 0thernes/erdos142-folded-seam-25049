module
public import FoldTable
public import FoldTableOrd
public import FoldChart

@[expose] public section

/-! Rational interpretation of the integer operations and single-segment primitives.
The global lookup and residual statements are separate proof obligations. -/
namespace FoldTableBridge
open FoldTable FoldTableOrd FoldChart

/-- Interpretation of Q = Int × Int as Rat. -/
def toRat (q : Q) : Rat := (q.1 : Rat) / (q.2 : Rat)

theorem E_tick_pos : (0 : Rat) < (E_tick : Rat) := by unfold E_tick; grind
theorem V_unit_pos : (0 : Rat) < (V_unit : Rat) := by unfold V_unit; grind

/-- gcdFuel returns a common divisor of a and b. -/
theorem gcdFuel_dvd : ∀ k a b, gcdFuel k a b ∣ a ∧ gcdFuel k a b ∣ b := by
  intro k; induction k with
  | zero => intro a b; simp [gcdFuel]
  | succ k ih =>
    intro a b
    cases b with
    | zero => simp [gcdFuel]
    | succ b =>
      simp only [gcdFuel]
      obtain ⟨h1, h2⟩ := ih (b + 1) (a % (b + 1))
      refine ⟨?_, h1⟩
      have hdiv := Nat.div_add_mod a (b + 1)
      have hm : gcdFuel k (b + 1) (a % (b + 1)) ∣ (b + 1) * (a / (b + 1)) :=
        Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
      have hs := Nat.dvd_add hm h2
      rwa [hdiv] at hs

theorem toRat_qNorm {a b : Int} (hb : b ≠ 0) : toRat (qNorm a b) = (a : Rat) / (b : Rat) := by
  unfold qNorm toRat
  -- Split on 0 ≤ b
  have hnd : ∀ (n d : Int), d ≠ 0 →
      (let g : Int := (gcdFuel 600 n.natAbs d.natAbs : Int)
       let p := if decide (1 < g) then (n / g, d / g) else (n, d)
       (p.1 : Rat) / (p.2 : Rat)) = (n : Rat) / (d : Rat) := by
    intro n d hd
    dsimp only
    split
    · rename_i hg
      have hg1 : 1 < (gcdFuel 600 n.natAbs d.natAbs : Int) := of_decide_eq_true hg
      obtain ⟨hdn_nat, hdd_nat⟩ := gcdFuel_dvd 600 n.natAbs d.natAbs
      have hdn : (gcdFuel 600 n.natAbs d.natAbs : Int) ∣ n :=
        Int.ofNat_dvd_left.mpr hdn_nat
      have hdd : (gcdFuel 600 n.natAbs d.natAbs : Int) ∣ d :=
        Int.ofNat_dvd_left.mpr hdd_nat
      have hne_g : (gcdFuel 600 n.natAbs d.natAbs : Int) ≠ 0 := by omega
      have hn_eq : (n / (gcdFuel 600 n.natAbs d.natAbs : Int)) * (gcdFuel 600 n.natAbs d.natAbs : Int) = n :=
        Int.ediv_mul_cancel hdn
      have hd_eq : (d / (gcdFuel 600 n.natAbs d.natAbs : Int)) * (gcdFuel 600 n.natAbs d.natAbs : Int) = d :=
        Int.ediv_mul_cancel hdd
      have hne_gr : ((gcdFuel 600 n.natAbs d.natAbs : Int) : Rat) ≠ 0 := by exact_mod_cast hne_g
      have hne_dr : (d : Rat) ≠ 0 := by exact_mod_cast hd
      have hnr : ((n / (gcdFuel 600 n.natAbs d.natAbs : Int) : Int) : Rat) *
          ((gcdFuel 600 n.natAbs d.natAbs : Int) : Rat) = (n : Rat) := by exact_mod_cast hn_eq
      have hdr : ((d / (gcdFuel 600 n.natAbs d.natAbs : Int) : Int) : Rat) *
          ((gcdFuel 600 n.natAbs d.natAbs : Int) : Rat) = (d : Rat) := by exact_mod_cast hd_eq
      grind
    · rfl
  by_cases h : 0 ≤ b
  · simp only [h,decide_true,↓reduceIte]
    exact hnd a b hb
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
    have hn := hnd (-a) (-b) (by omega)
    exact hn.trans (by push_cast; grind)

theorem qNorm_denom_pos {a b : Int} (hb : b ≠ 0) : 0 < (qNorm a b).2 := by
  unfold qNorm
  have hpos : ∀ (n d : Int), 0 < d →
      0 < (let g : Int := (gcdFuel 600 n.natAbs d.natAbs : Int)
           if decide (1 < g) then (n / g, d / g) else (n, d)).2 := by
    intro n d hd
    dsimp only
    split
    · rename_i hg
      have hg1 : 1 < (gcdFuel 600 n.natAbs d.natAbs : Int) := of_decide_eq_true hg
      obtain ⟨_, hdd_nat⟩ := gcdFuel_dvd 600 n.natAbs d.natAbs
      have hdd : (gcdFuel 600 n.natAbs d.natAbs : Int) ∣ d := Int.ofNat_dvd_left.mpr hdd_nat
      have hle : (gcdFuel 600 n.natAbs d.natAbs : Int) ≤ d := Int.le_of_dvd hd hdd
      exact Int.ediv_pos_of_pos_of_dvd hd (by omega) hdd
    · exact hd
  by_cases h : 0 ≤ b
  · simp only [h,decide_true,↓reduceIte]
    exact hpos a b (by omega)
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
    exact hpos (-a) (-b) (by omega)

theorem toRat_rAdd {a b : Q} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (rAdd a b) = toRat a + toRat b := by
  unfold toRat rAdd; dsimp only
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hbr : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb
  push_cast; grind

theorem toRat_rSub {a b : Q} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (rSub a b) = toRat a - toRat b := by
  unfold toRat rSub; dsimp only
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hbr : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb
  push_cast; grind

theorem toRat_rMul {a b : Q} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (rMul a b) = toRat a * toRat b := by
  unfold toRat rMul; dsimp only
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hbr : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb
  push_cast; grind

private theorem mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by grind

theorem toRat_rLt {a b : Q} (ha : 0 < a.2) (hb : 0 < b.2) :
    rLt a b = true ↔ toRat a < toRat b := by
  unfold rLt toRat
  have har : (0 : Rat) < (a.2 : Rat) := by exact_mod_cast ha
  have hbr : (0 : Rat) < (b.2 : Rat) := by exact_mod_cast hb
  rw [decide_eq_true_eq, Rat.div_lt_iff har, Rat.div_def (b.1 : Rat), mul_right_comm,
    ← Rat.div_def, Rat.lt_div_iff hbr]
  constructor <;> intro h <;> exact_mod_cast h

theorem toRat_qAdd {a b : Q} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (qAdd a b) = toRat a + toRat b := by
  unfold qAdd; rw [toRat_qNorm (Int.mul_ne_zero ha hb)]
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hbr : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb
  unfold toRat; push_cast; grind

theorem toRat_qSub {a b : Q} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (qSub a b) = toRat a - toRat b := by
  unfold qSub; rw [toRat_qNorm (Int.mul_ne_zero ha hb)]
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hbr : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb
  unfold toRat; push_cast; grind

theorem toRat_qMul {a b : Q} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (qMul a b) = toRat a * toRat b := by
  unfold qMul; rw [toRat_qNorm (Int.mul_ne_zero ha hb)]
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hbr : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb
  unfold toRat; push_cast; grind

theorem toRat_qDiv {a b : Q} (ha : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) :
    toRat (qDiv a b) = toRat a / toRat b := by
  unfold qDiv; rw [toRat_qNorm (Int.mul_ne_zero ha hb1)]
  have har : (a.2 : Rat) ≠ 0 := by exact_mod_cast ha
  have hb1r : (b.1 : Rat) ≠ 0 := by exact_mod_cast hb1
  have hb2r : (b.2 : Rat) ≠ 0 := by exact_mod_cast hb2
  unfold toRat; push_cast; grind

theorem toRat_qLt {a b : Q} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLt a b = true ↔ toRat a < toRat b := toRat_rLt ha hb

theorem toRat_qLe {a b : Q} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLe a b = true ↔ toRat a ≤ toRat b := by
  unfold qLe toRat
  have har : (0 : Rat) < (a.2 : Rat) := by exact_mod_cast ha
  have hbr : (0 : Rat) < (b.2 : Rat) := by exact_mod_cast hb
  rw [decide_eq_true_eq, ← Rat.not_lt, Rat.div_lt_iff hbr, Rat.div_def (a.1 : Rat),
    mul_right_comm, ← Rat.div_def, Rat.lt_div_iff har, Rat.not_lt]
  constructor <;> intro h <;> exact_mod_cast h

private theorem divMono {x y d : Rat} (h : x ≤ y) (hd : 0 ≤ d) : x / d ≤ y / d := by
  rw [Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right h
  rcases Rat.le_iff_lt_or_eq.mp hd with h | h
  · exact Rat.le_of_lt (Rat.inv_pos.mpr h)
  · rw [← h, Rat.inv_zero]; exact Rat.le_refl

private theorem divPos {x d : Rat} (h : 0 < x) (hd : 0 < d) : 0 < x / d :=
  Rat.mul_pos h (Rat.inv_pos.mpr hd)

private theorem divNN {x d : Rat} (h : 0 ≤ x) (hd : 0 ≤ d) : 0 ≤ x / d := by
  have hh := divMono h hd
  simpa only [Rat.div_def, Rat.zero_mul] using hh

/-- Exact Rat evaluation of P (n=0), U1_raw (n=1), U2_raw (n=2), U3_raw (n=3) on a segment. -/
def evalSegRat (t : Rat) (n : Nat) (seg : Seg) : Rat :=
  let w := t * (E_tick : Rat) - (seg.x0 : Rat)
  let dx := ((seg.x1 - seg.x0 : Int) : Rat)
  let rv := if w = 0 then (seg.z0 : Rat) else (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * w / dx
  if n == 0 then rv / (V_unit : Rat)
  else if n == 1 then
    ((seg.s0.S1 : Rat) + w * ((seg.z0 : Rat) + rv)) / (2 * (E_tick : Rat) * (V_unit : Rat))
  else if n == 2 then
    ((seg.s0.S2 : Rat) + 3 * (seg.s0.S1 : Rat) * w + w * w * (2 * (seg.z0 : Rat) + rv)) /
      (6 * (E_tick : Rat) * (E_tick : Rat) * (V_unit : Rat))
  else
    ((seg.s0.S3 : Rat) + 4 * (seg.s0.S2 : Rat) * w + 6 * (seg.s0.S1 : Rat) * w * w +
      w * w * w * (3 * (seg.z0 : Rat) + rv)) /
      (24 * (E_tick : Rat) * (E_tick : Rat) * (E_tick : Rat) * (V_unit : Rat))

def evalInSegsRat (t : Rat) (n : Nat) (endVal : Rat) : List Seg → Rat
  | [] => endVal
  | seg :: rest =>
    if t * (E_tick : Rat) < (seg.x1 : Rat) then evalSegRat t n seg
    else evalInSegsRat t n endVal rest

def evalInBlocksRat (t : Rat) (n : Nat) (endVal : Rat) : List SegBlock → Rat
  | [] => endVal
  | blk :: rest =>
    if t * (E_tick : Rat) < (blk.xMax : Rat) then evalInSegsRat t n endVal blk.segs
    else evalInBlocksRat t n endVal rest

def evalRawRat (t : Rat) (n : Nat) : Rat :=
  let (blks, fx, fz, fs) := buildBlocks
  let endVal := evalSegRat t n ⟨fx, fx + 1, fz, fz, fs⟩
  evalInBlocksRat t n endVal blks

def P_rat (t : Rat) : Rat := evalRawRat t 0

def U1_rat (t : Rat) : Rat := evalRawRat t 1 - evalRawRat (-1 / 2) 1

def U2_rat (t : Rat) : Rat :=
  evalRawRat t 2 - evalRawRat (-1 / 2) 2 - (t - (-1 / 2)) * evalRawRat (-1 / 2) 1

def U3_rat (t : Rat) : Rat :=
  let tm := t - (-1 / 2)
  evalRawRat t 3 - evalRawRat (-1 / 2) 3 - tm * evalRawRat (-1 / 2) 2 -
    tm * tm * evalRawRat (-1 / 2) 1 / 2

def vc_rat : Rat := U1_rat (2 / 3)
def unt_rat : Rat := U1_rat (-1 / 3)

/-- Exact Rat R(t) and W(t) matching exact/one.py lines 40-44. -/
def R_rat (t : Rat) : Rat :=
  if t ≤ 0 then (1 / 2) * U1_rat ((19 / 16) * t + 2 / 3)
  else if t ≤ 8 / 19 then (3 / 4) * vc_rat - (1 / 4) * U1_rat (2 / 3 - (19 / 8) * t)
  else (3 * vc_rat - unt_rat) / 4

def W_rat (t : Rat) : Rat :=
  if t ≤ 24 / 65 then (1 / 2) * U1_rat (-(1 / 6) * t - 1 / 3)
  else if t ≤ 8 / 19 then (1 / 2) * U1_rat ((19 / 16) * t - 5 / 6)
  else (1 / 2) * unt_rat

/-- Single-segment bridge: evalSeg0 and evalSeg1 match evalSegRat. -/
theorem toRat_evalSeg0 {tn td : Int} {seg : Seg} (htd : 0 < td) (hdx : seg.x0 < seg.x1) :
    toRat (evalSeg0 tn td seg) = evalSegRat ((tn : Rat) / (td : Rat)) 0 seg ∧
    0 < (evalSeg0 tn td seg).2 := by
  cases seg with | mk x0 x1 z0 z1 s0 =>
  change x0 < x1 at hdx
  unfold evalSeg0 evalSegRat toRat; dsimp only
  have htdr : (0 : Rat) < (td : Rat) := by exact_mod_cast htd
  have hdxr : (0 : Rat) < ((x1 - x0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) < x1 - x0)
  have hVr : (0 : Rat) < (V_unit : Rat) := V_unit_pos
  have hVi : (0 : Int) < V_unit := by unfold V_unit; omega
  have hw_eq : (tn : Rat) / (td : Rat) * (E_tick : Rat) - (x0 : Rat) =
      ((tn * E_tick - x0 * td : Int) : Rat) / (td : Rat) := by push_cast; grind
  split
  · rename_i hw
    have hw0 : tn * E_tick - x0 * td = 0 := beq_iff_eq.mp hw
    have hwr : (tn : Rat) / (td : Rat) * (E_tick : Rat) - (x0 : Rat) = 0 := by rw [hw_eq, hw0]; grind
    simp only [hwr, ↓reduceIte]
    exact ⟨rfl, hVi⟩
  · rename_i hw
    have hw0 : tn * E_tick - x0 * td ≠ 0 := fun h => hw (beq_iff_eq.mpr h)
    have hwr : (tn : Rat) / (td : Rat) * (E_tick : Rat) - (x0 : Rat) ≠ 0 := by
      rw [hw_eq]; intro h
      have : ((tn * E_tick - x0 * td : Int) : Rat) = 0 := by grind
      exact hw0 (by exact_mod_cast this)
    simp only [hwr, ↓reduceIte]
    refine ⟨?_, Int.mul_pos (Int.mul_pos htd (by omega)) hVi⟩
    rw [hw_eq]
    have h1 : (td : Rat) * ((x1 - x0 : Int) : Rat) * (V_unit : Rat) ≠ 0 := by
      have := Rat.mul_pos (Rat.mul_pos htdr hdxr) hVr; grind
    have h2 : (V_unit : Rat) ≠ 0 := by grind
    have h3 : (td : Rat) ≠ 0 := by grind
    have h4 : ((x1 - x0 : Int) : Rat) ≠ 0 := by grind
    push_cast at hdxr h1 h4 ⊢
    -- Clear (x1 - x0) and td on RHS first
    have hrhs : ((z0 : Rat) + ((z1 : Rat) - (z0 : Rat)) * (((tn : Rat) * (E_tick : Rat) - (x0 : Rat) * (td : Rat)) / (td : Rat)) / ((x1 : Rat) - (x0 : Rat))) *
        ((td : Rat) * ((x1 : Rat) - (x0 : Rat))) =
        (z0 : Rat) * ((td : Rat) * ((x1 : Rat) - (x0 : Rat))) +
        ((z1 : Rat) - (z0 : Rat)) * ((tn : Rat) * (E_tick : Rat) - (x0 : Rat) * (td : Rat)) := by grind
    grind

theorem toRat_evalSeg1 {tn td : Int} {seg : Seg} (htd : 0 < td) (hdx : seg.x0 < seg.x1) :
    toRat (evalSeg1 tn td seg) = evalSegRat ((tn : Rat) / (td : Rat)) 1 seg ∧
    0 < (evalSeg1 tn td seg).2 := by
  cases seg with | mk x0 x1 z0 z1 s0 =>
  cases s0 with | mk s1 s2 s3 =>
  change x0 < x1 at hdx
  unfold evalSeg1 evalSegRat toRat; dsimp only
  have htdr : (0 : Rat) < (td : Rat) := by exact_mod_cast htd
  have hdxr : (0 : Rat) < ((x1 - x0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) < x1 - x0)
  have hEr : (0 : Rat) < (E_tick : Rat) := E_tick_pos
  have hVr : (0 : Rat) < (V_unit : Rat) := V_unit_pos
  have hEi : (0 : Int) < E_tick := by unfold E_tick; omega
  have hVi : (0 : Int) < V_unit := by unfold V_unit; omega
  have hw_eq : (tn : Rat) / (td : Rat) * (E_tick : Rat) - (x0 : Rat) =
      ((tn * E_tick - x0 * td : Int) : Rat) / (td : Rat) := by push_cast; grind
  split
  · rename_i hw
    have hw0 : tn * E_tick - x0 * td = 0 := beq_iff_eq.mp hw
    have hwr : (tn : Rat) / (td : Rat) * (E_tick : Rat) - (x0 : Rat) = 0 := by rw [hw_eq, hw0]; grind
    simp only [hwr, ↓reduceIte]
    refine ⟨?_, Int.mul_pos (Int.mul_pos (by omega) hEi) hVi⟩
    push_cast; grind
  · rename_i hw
    have hw0 : tn * E_tick - x0 * td ≠ 0 := fun h => hw (beq_iff_eq.mpr h)
    have hwr : (tn : Rat) / (td : Rat) * (E_tick : Rat) - (x0 : Rat) ≠ 0 := by
      rw [hw_eq]; intro h
      have : ((tn * E_tick - x0 * td : Int) : Rat) = 0 := by grind
      exact hw0 (by exact_mod_cast this)
    simp only [hwr, ↓reduceIte]
    refine ⟨?_, Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hEi) hVi) htd) (Int.mul_pos htd (by omega))⟩
    rw [hw_eq]
    have hEne : (E_tick : Rat) ≠ 0 := by grind
    have hVne : (V_unit : Rat) ≠ 0 := by grind
    have htdne : (td : Rat) ≠ 0 := by grind
    have hdxne : ((x1 - x0 : Int) : Rat) ≠ 0 := by grind
    let w1 : Rat := (tn : Rat) * (E_tick : Rat) - (x0 : Rat) * (td : Rat)
    let dxr : Rat := (x1 : Rat) - (x0 : Rat)
    let dr : Rat := (td : Rat) * dxr
    have hdx_eq : ((x1 - x0 : Int) : Rat) = dxr := by dsimp only [dxr]; push_cast; rfl
    have hw1_eq : ((tn * E_tick - x0 * td : Int) : Rat) = w1 := by dsimp only [w1]; push_cast; rfl
    have hdxne' : dxr ≠ 0 := by rw [← hdx_eq]; exact hdxne
    have hdrne : dr ≠ 0 := by dsimp only [dr]; exact Rat.ne_of_gt (Rat.mul_pos htdr (show 0 < dxr by rw [← hdx_eq]; exact hdxr))
    have h2EVne : 2 * (E_tick : Rat) * (V_unit : Rat) ≠ 0 := by have := Rat.mul_pos (Rat.mul_pos (by grind : (0:Rat) < 2) hEr) hVr; grind
    rw [hdx_eq, hw1_eq]
    have hnum_eq : ((s1 : Rat) + w1 / (td : Rat) * ((z0 : Rat) + ((z0 : Rat) + ((z1 - z0 : Int) : Rat) * (w1 / (td : Rat)) / dxr))) *
        ((td : Rat) * dr) =
        (s1 : Rat) * ((td : Rat) * dr) + w1 * (2 * (z0 : Rat) * dr + ((z1 - z0 : Int) : Rat) * w1) := by
      dsimp only [dr]; grind
    have hden_eq : ((2 * E_tick * V_unit * td * (td * (x1 - x0)) : Int) : Rat) =
        (2 * (E_tick : Rat) * (V_unit : Rat)) * ((td : Rat) * dr) := by
      dsimp only [dr, dxr]; push_cast; grind
    rw [hden_eq]
    have htop_eq : ((s1 * (td * (td * (x1 - x0))) + (tn * E_tick - x0 * td) * (2 * z0 * (td * (x1 - x0)) + (z1 - z0) * (tn * E_tick - x0 * td)) : Int) : Rat) =
        (s1 : Rat) * ((td : Rat) * dr) + w1 * (2 * (z0 : Rat) * dr + ((z1 - z0 : Int) : Rat) * w1) := by
      dsimp only [dr, dxr, w1]; push_cast; grind
    rw [htop_eq, ← hnum_eq]
    have htddr_ne : (td : Rat) * dr ≠ 0 := by grind
    rw [Rat.div_def, Rat.inv_mul_rev, ← Rat.mul_assoc, ← Rat.div_def _ ((td : Rat) * dr), Rat.mul_div_cancel htddr_ne]
    rfl


/-- Cross-multiply helper to avoid ringSteps explosion on rational divisions. -/
private theorem div_eq_div_of_mul {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have hb1 : b * (1 / b) = 1 := by grind
  have hd1 : d * (1 / d) = 1 := by grind
  grind

/-- Exact single-segment identities for evalSegRat. -/
theorem evalSegRat_0_bounds {t : Rat} {seg : Seg}
    (hx : seg.x0 < seg.x1) (hz0 : 0 < seg.z0) (hz : seg.z0 ≤ seg.z1) (hz1 : seg.z1 ≤ V_unit)
    (ht0 : (seg.x0 : Rat) ≤ t * (E_tick : Rat)) (ht1 : t * (E_tick : Rat) ≤ (seg.x1 : Rat)) :
    (seg.z0 : Rat) / (V_unit : Rat) ≤ evalSegRat t 0 seg ∧
    evalSegRat t 0 seg ≤ (seg.z1 : Rat) / (V_unit : Rat) ∧
    0 < evalSegRat t 0 seg ∧ evalSegRat t 0 seg ≤ 1 := by
  unfold evalSegRat; dsimp only
  have hdx : (0 : Rat) < ((seg.x1 - seg.x0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) < seg.x1 - seg.x0)
  have hdz : (0 : Rat) ≤ ((seg.z1 - seg.z0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) ≤ seg.z1 - seg.z0)
  have hz0r : (0 : Rat) < (seg.z0 : Rat) := by exact_mod_cast hz0
  have hz1r : (seg.z1 : Rat) ≤ (V_unit : Rat) := by exact_mod_cast hz1
  have hVr : (0 : Rat) < (V_unit : Rat) := V_unit_pos
  have hw0 : (0 : Rat) ≤ t * (E_tick : Rat) - (seg.x0 : Rat) := by grind
  have hw1 : t * (E_tick : Rat) - (seg.x0 : Rat) ≤ ((seg.x1 - seg.x0 : Int) : Rat) := by push_cast; grind
  simp only [show (0 == 0) = true from rfl, ↓reduceIte]
  split
  · refine ⟨Rat.le_refl, ?_, ?_, ?_⟩
    · have : (seg.z0 : Rat) ≤ (seg.z1 : Rat) := by exact_mod_cast hz
      exact divMono this (by grind)
    · exact divPos hz0r hVr
    · have : (seg.z0 : Rat) ≤ (V_unit : Rat) := by exact_mod_cast (Int.le_trans hz hz1)
      have h := divMono this (by grind : (0 : Rat) ≤ (V_unit : Rat))
      grind
  · have hq0 : 0 ≤ (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat) :=
      divNN hw0 (by grind)
    have hq1 : (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat) ≤ 1 := by
      have := divMono hw1 (by grind : (0 : Rat) ≤ ((seg.x1 - seg.x0 : Int) : Rat))
      grind
    have hprod0 : 0 ≤ ((seg.z1 - seg.z0 : Int) : Rat) * ((t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat)) :=
      Rat.mul_nonneg hdz hq0
    have hprod1 : ((seg.z1 - seg.z0 : Int) : Rat) * ((t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat)) ≤
        ((seg.z1 - seg.z0 : Int) : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hq1 hdz; grind
    have hnum_lo : (seg.z0 : Rat) ≤ (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat) := by grind
    have hnum_hi : (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat) ≤ (seg.z1 : Rat) := by push_cast at *; grind
    refine ⟨divMono hnum_lo (by grind),
            divMono hnum_hi (by grind),
            divPos (by grind) hVr, ?_⟩
    have := divMono (Rat.le_trans hnum_hi hz1r) (by grind : (0 : Rat) ≤ (V_unit : Rat))
    grind

theorem evalSegRat_0_mono {x y : Rat} {seg : Seg}
    (hx : seg.x0 < seg.x1) (hz : seg.z0 ≤ seg.z1) (hxy : x ≤ y) :
    evalSegRat x 0 seg ≤ evalSegRat y 0 seg := by
  unfold evalSegRat; dsimp only
  have hdx : (0 : Rat) < ((seg.x1 - seg.x0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) < seg.x1 - seg.x0)
  have hdz : (0 : Rat) ≤ ((seg.z1 - seg.z0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) ≤ seg.z1 - seg.z0)
  have hEr : (0 : Rat) < (E_tick : Rat) := E_tick_pos
  have hVr : (0 : Rat) < (V_unit : Rat) := V_unit_pos
  have hwx : x * (E_tick : Rat) - (seg.x0 : Rat) ≤ y * (E_tick : Rat) - (seg.x0 : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right hxy (by grind : (0 : Rat) ≤ (E_tick : Rat)); grind
  have hrv : ∀ t : Rat,
      (if t * (E_tick : Rat) - (seg.x0 : Rat) = 0 then (seg.z0 : Rat)
       else (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat)) =
      (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat) := by
    intro t; split
    · rename_i h; rw [h]; grind
    · rfl
  rw [hrv x, hrv y]
  have h1 := Rat.mul_le_mul_of_nonneg_left hwx hdz
  have h2 := divMono h1 (by grind : (0 : Rat) ≤ ((seg.x1 - seg.x0 : Int) : Rat))
  exact divMono (by grind) (by grind)

/-- Exact trapezoid identity on a single segment:
    U1(y) - U1(x) = (y - x) * (P(x) + P(y)) / 2! -/
theorem evalSegRat_1_trapezoid {x y : Rat} {seg : Seg} (hx : seg.x0 < seg.x1) :
    evalSegRat y 1 seg - evalSegRat x 1 seg =
    (y - x) * (evalSegRat x 0 seg + evalSegRat y 0 seg) / 2 := by
  unfold evalSegRat; dsimp only
  have hdx : (0 : Rat) < ((seg.x1 - seg.x0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) < seg.x1 - seg.x0)
  have hEr : (0 : Rat) < (E_tick : Rat) := E_tick_pos
  have hVr : (0 : Rat) < (V_unit : Rat) := V_unit_pos
  have hrv : ∀ t : Rat,
      (if t * (E_tick : Rat) - (seg.x0 : Rat) = 0 then (seg.z0 : Rat)
       else (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat)) =
      (seg.z0 : Rat) + ((seg.z1 - seg.z0 : Int) : Rat) * (t * (E_tick : Rat) - (seg.x0 : Rat)) / ((seg.x1 - seg.x0 : Int) : Rat) := by
    intro t; split
    · rename_i h; rw [h]; grind
    · rfl
  rw [hrv x, hrv y]
  have hdx_ne : ((seg.x1 - seg.x0 : Int) : Rat) ≠ 0 := by grind
  have hE_ne : (E_tick : Rat) ≠ 0 := by grind
  have hV_ne : (V_unit : Rat) ≠ 0 := by grind
  -- Clear denominators via let bindings
  let wx := x * (E_tick : Rat) - (seg.x0 : Rat)
  let wy := y * (E_tick : Rat) - (seg.x0 : Rat)
  let dx := ((seg.x1 - seg.x0 : Int) : Rat)
  let dz := ((seg.z1 - seg.z0 : Int) : Rat)
  have hyx : y - x = (wy - wx) / (E_tick : Rat) := by dsimp only [wx, wy]; grind
  rw [hyx]
  have hnum : ((seg.s0.S1 : Rat) + wy * ((seg.z0 : Rat) + ((seg.z0 : Rat) + dz * wy / dx))) -
      ((seg.s0.S1 : Rat) + wx * ((seg.z0 : Rat) + ((seg.z0 : Rat) + dz * wx / dx))) =
      (wy - wx) * (((seg.z0 : Rat) + dz * wx / dx) + ((seg.z0 : Rat) + dz * wy / dx)) := by
    have : wy * (dz * wy / dx) - wx * (dz * wx / dx) = (wy - wx) * (dz * wx / dx + dz * wy / dx) := by grind
    grind
  grind

/-- Segment right-endpoint continuity of evalSegRat for n=1:
    evalSegRat (x1/E) 1 seg = (step seg.s0 (x1 - x0) z0 z1).S1 / (2*E*V). -/
theorem evalSegRat_1_right {seg : Seg} (hx : seg.x0 < seg.x1) :
    evalSegRat ((seg.x1 : Rat) / (E_tick : Rat)) 1 seg =
    ((seg.s0.S1 + (seg.x1 - seg.x0) * (seg.z0 + seg.z1) : Int) : Rat) /
      (2 * (E_tick : Rat) * (V_unit : Rat)) := by
  unfold evalSegRat; dsimp only
  have hEr : (0 : Rat) < (E_tick : Rat) := E_tick_pos
  have hdx : (0 : Rat) < ((seg.x1 - seg.x0 : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) < seg.x1 - seg.x0)
  have hw : (seg.x1 : Rat) / (E_tick : Rat) * (E_tick : Rat) - (seg.x0 : Rat) = ((seg.x1 - seg.x0 : Int) : Rat) := by
    push_cast; grind
  rw [hw]
  have hne : ((seg.x1 - seg.x0 : Int) : Rat) ≠ 0 := by grind
  simp only [hne, ↓reduceIte]
  push_cast; grind

theorem evalSegRat_1_left {seg : Seg} :
    evalSegRat ((seg.x0 : Rat) / (E_tick : Rat)) 1 seg =
    (seg.s0.S1 : Rat) / (2 * (E_tick : Rat) * (V_unit : Rat)) := by
  unfold evalSegRat; dsimp only
  have hEr : (0 : Rat) < (E_tick : Rat) := E_tick_pos
  have hw : (seg.x0 : Rat) / (E_tick : Rat) * (E_tick : Rat) - (seg.x0 : Rat) = 0 := by grind
  rw [hw]; simp only [↓reduceIte]; grind

/-- Segment-level U1 antiderivative bounds (immediate from trapezoid + monotonicity!). -/
theorem evalSegRat_1_antideriv {x y : Rat} {seg : Seg}
    (hx : seg.x0 < seg.x1) (hz : seg.z0 ≤ seg.z1) (hxy : x ≤ y) :
    evalSegRat x 0 seg * (y - x) ≤ evalSegRat y 1 seg - evalSegRat x 1 seg ∧
    evalSegRat y 1 seg - evalSegRat x 1 seg ≤ evalSegRat y 0 seg * (y - x) := by
  rw [evalSegRat_1_trapezoid hx]
  have hm := evalSegRat_0_mono hx hz hxy
  have h1 : (y - x) * (2 * evalSegRat x 0 seg) ≤ (y - x) * (evalSegRat x 0 seg + evalSegRat y 0 seg) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
  have h2 : (y - x) * (evalSegRat x 0 seg + evalSegRat y 0 seg) ≤ (y - x) * (2 * evalSegRat y 0 seg) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
  grind

end FoldTableBridge

#print axioms FoldTableBridge.toRat_evalSeg0
#print axioms FoldTableBridge.toRat_evalSeg1
#print axioms FoldTableBridge.evalSegRat_0_bounds
#print axioms FoldTableBridge.evalSegRat_1_antideriv
