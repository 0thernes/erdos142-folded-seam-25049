module
public import FoldCellSpec
public import FoldBranch

@[expose] public section
namespace FoldMassFormula
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup FoldChart FoldCell FoldBranch

def raw (x : Rat) := evalRawRat x 1

theorem high_diff {x y : Rat} (hx : p_star ≤ x) (hy : p_star ≤ y) :
    raw y - raw x = y-x := by
  have h1 := P_rat_one_of_ge_p_star hx
  have h2 := P_rat_one_of_ge_p_star hy
  have h0 : -11/20 ≤ p_star := by decide +kernel
  by_cases h : x ≤ y
  · have hh := (spline.secant x y (by rw [Xmin]; exact Rat.le_trans h0 hx) h).2
    change P_rat x * (y-x) ≤ raw y-raw x ∧ raw y-raw x ≤ P_rat y * (y-x) at hh
    rw [h1,h2] at hh; grind
  · have hh := (spline.secant y x (by rw [Xmin]; exact Rat.le_trans h0 hy) (by grind)).2
    change P_rat y * (x-y) ≤ raw x-raw y ∧ raw x-raw y ≤ P_rat x * (x-y) at hh
    rw [h1,h2] at hh; grind

theorem direct_mass {M C : Rat} (h : M ≤ C) (hl : C ≤ M+1/2) :
    ordinaryMass M C = (raw (ZL C) - raw (ZL M))/2 := by
  have h1 : max M (min (M+1/2) C) = C := by grind
  have h2 : max (M+1/2) C = M+1/2 := by grind
  unfold ordinaryMass
  rw [h1,h2]
  unfold G U1_rat raw; grind

theorem both_mass {M C : Rat} (h : -1/12 ≤ M) (hu : M ≤ 11/240) (hc : M+1/2 ≤ C) :
    ordinaryMass M C = (3*raw (2/3) - raw (ZH C))/4 - raw (ZL M)/2 := by
  have h1 : max M (min (M+1/2) C) = M+1/2 := by grind
  have h2 : max (M+1/2) C = C := by grind
  have hm := high_diff (x:=2/3) (y:=ZL (M+1/2)) (by decide +kernel) (by unfold p_star ZL; grind)
  have hn := high_diff (x:=2/3) (y:=ZH (M+1/2)) (by decide +kernel) (by unfold p_star ZH; grind)
  have hz : 2 * ZL (M+1/2) + ZH (M+1/2) = 2 := by unfold ZL ZH; grind
  unfold ordinaryMass
  rw [h1,h2]
  unfold G H U1_rat
  unfold raw at *
  grind

def Region (r : Reg) (t : Rat) :=
  match r with
  | .neg => -11/20 ≤ t ∧ t ≤ 0
  | .first => 0 ≤ t ∧ t ≤ 24/65
  | .second => 24/65 ≤ t ∧ t ≤ 8/19
  | .flat => 8/19 ≤ t

theorem permitted {r : Reg} {i j : Int} (a : allowed r i j) (hi : x_min_tick ≤ i)
    {t : Rat} (hl : X i ≤ t) (hu : t ≤ X j) : Region r t := by
  have hh := Xle hi
  rw [Xmin] at hh
  have ez : X 0 = 0 := by decide +kernel
  have ek : X knot_tick = 24/65 := by decide +kernel
  have ep : X plat_tick = 8/19 := by decide +kernel
  cases r <;> simp only [allowed,Region] at *
  · have h := Xle a; grind
  · have h := Xle a.1; have h' := Xle a.2; grind
  · have h := Xle a.1; have h' := Xle a.2; grind
  · have h := Xle a; grind

theorem pos_case {r : Reg} {t : Rat} (hn : r ≠ .neg) (hr : Region r t) :
    -1/12 ≤ m_floor t ∧ m_floor t ≤ 11/240 ∧ m_floor t + 1/2 ≤ C_cap t ∧
    ZH (C_cap t) = A r t ∧ ZL (m_floor t) = W r t := by
  cases r <;> simp only [Region,m_floor,C_cap,g_c,b_c,ZL,ZH,A,W] at * <;> grind

theorem formula {r : Reg} {t : Rat} (hr : Region r t) :
    ordinaryMass (m_floor t) (C_cap t) = L evalRawRat r t t := by
  by_cases hn : r = .neg
  · subst r
    have h : m_floor t ≤ C_cap t ∧ C_cap t ≤ m_floor t+1/2 ∧
        ZL (C_cap t) = A .neg t ∧ ZL (m_floor t) = W .neg t := by
      simp only [Region,m_floor,C_cap,g_c,b_c,ZL,A,W] at *; grind
    rw [direct_mass h.1 h.2.1,h.2.2.1,h.2.2.2]
    simp only [L,raw,Rat.sub_self,Rat.mul_zero,Rat.add_zero]
  · obtain ⟨h1,h2,h3,h4,h5⟩ := pos_case hn hr
    rw [both_mass h1 h2 h3,h4,h5]
    cases r <;> first | rfl | contradiction

end FoldMassFormula
#print axioms FoldMassFormula.formula
