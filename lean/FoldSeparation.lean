module
public import FoldMassFormula

@[expose] public section
namespace FoldSeparation
open FoldChart FoldTableBridge FoldSpline FoldMassFormula FoldBranch FoldRows

def F (c : Rat) := if c ≤ 1/2 then G c else H c + (3/4)*vc_rat

theorem strip {q : Rat} (hl : 1/2-1/12 ≤ q) (hu : q ≤ 1/2+11/240) :
    G q = H q + (3/4)*vc_rat := by
  have h1 := high_diff (x:=2/3) (y:=ZL q) (by decide +kernel) (by unfold p_star ZL; grind)
  have h2 := high_diff (x:=2/3) (y:=ZH q) (by decide +kernel) (by unfold p_star ZH; grind)
  have h3 : 2*ZL q + ZH q = 2 := by unfold ZL ZH; grind
  unfold G H vc_rat U1_rat
  unfold raw at *
  grind

theorem separated {M C : Rat} (hl : -1/12 ≤ M) (hu : M ≤ 11/240) (hc : M ≤ C) :
    ordinaryMass M C = F C - G M := by
  by_cases h : C ≤ M+1/2
  · have hF : F C = G C := by
      unfold F; split
      · rfl
      · exact (strip (by grind) (by grind)).symm
    rw [hF,direct_mass hc h]
    unfold G U1_rat raw; grind
  · have hF : F C = H C + (3/4)*vc_rat := by
      unfold F; split
      · exact strip (by grind) (by grind)
      · rfl
    rw [hF,both_mass hl hu (by grind)]
    unfold G H vc_rat U1_rat raw; grind

theorem capR (x : Rat) : F (C_cap x) = R_rat x := by
  unfold F C_cap b_c R_rat
  by_cases hx : x ≤ 0
  · have hc : min (1/2+19/16*x/2) (3/4) = 1/2+19/16*x/2 := by grind
    rw [hc,ite_eq_left hx,ite_eq_left (by grind : 1/2+19/16*x/2 ≤ 1/2)]
    unfold G
    rw [show ZL (1/2+19/16*x/2) = 19/16*x+2/3 by unfold ZL; grind]
    grind
  · rw [ite_eq_right hx,ite_eq_right (by grind : ¬min (1/2+19/16*x/2) (3/4) ≤ 1/2)]
    unfold H
    split
    · rename_i h
      rw [show ZH (min (1/2+19/16*x/2) (3/4)) = 2/3-19/8*x by unfold ZH; grind]
      grind
    · rename_i h
      rw [show ZH (min (1/2+19/16*x/2) (3/4)) = -1/3 by unfold ZH; grind]
      unfold unt_rat; grind

theorem floorW (x : Rat) : G (m_floor x) = W_rat x := by
  unfold W_rat G
  split
  · rw [show ZL (m_floor x) = -(1/6)*x-1/3 by unfold ZL m_floor b_c g_c; grind]
    grind
  · split
    · rw [show ZL (m_floor x) = 19/16*x-5/6 by unfold ZL m_floor b_c g_c; grind]
      grind
    · rw [show ZL (m_floor x) = -1/3 by unfold ZL m_floor b_c g_c; grind]; unfold unt_rat; grind

theorem cost {x y : Rat} (hx : InStateI x) (hy : InStateI y) :
    D (m_floor y) (C_cap x) = (R_rat x - W_rat y - 12*eta)/lam := by
  have h1 := m_floor_le hy
  have h2 : m_floor y ≤ C_cap x := by unfold C_cap b_c; unfold InStateI at hx; grind
  unfold D
  rw [separated (m_floor_ge hy) h1 h2,capR,floorW]

def d (r : Rat) := 4729/18000+19*r/8
def t (r : Rat) := (24+109/450+14649/1000-19*r)/122
def sw (r : Rat) := 131/240+19*r/8

theorem low_piece (r u : Rat) : seamX0 r u =
    if u ≤ d r then a_c+2*u else seamXD r u := by
  unfold seamX0 seamXD x0 b_c a_c d; grind

theorem high_piece (r u : Rat) : seamY r u =
    if u ≤ sw r then 35/24-19*r/4-2*u else 51/20-4*u := by
  unfold seamY seamYV seamC c0 b_c a_c ap_c sw; grind

theorem ordered {r : Rat} (hl : -14/1000 ≤ r) (hu : r ≤ 22/1000) :
    0 < d r ∧ d r < t r ∧ t r < seamL r ∧ seamL r < sw r ∧
    sw r < seamU r ∧ sw r < P_star := by
  unfold seamU seamL L0 b_c g_c sw d t P_star
  grind

theorem common_floor {r u : Rat} (hl : -14/1000 ≤ r) (hu : r ≤ 22/1000) :
    lowM r u = if u ≤ t r then m_floor (seamX0 r u) else m_floor (seamX1 u) := by
  unfold lowM
  have he : seamX0 r u ≤ seamX1 u := by unfold seamX0 seamX1 a_c ap_c; grind
  have ht : 8*seamXD r u + 57*seamX1 u = 24 + 122*(u-t r) := by
    unfold t seamXD x0 b_c seamX1 ap_c; grind
  have hcut : d r < t r := (ordered hl hu).2.1
  have h0 : u ≤ t r → seamX0 r u ≤ 24/65 := by
    unfold seamX0 seamXD x0 b_c t; grind
  have h1 : t r < u → 24/65 ≤ seamX1 u := by
    unfold seamX1 ap_c t; grind
  have h2 : t r < u → seamX0 r u = seamXD r u := by rw [low_piece]; grind
  have hpos : t r < u → 0 ≤ seamX0 r u := by
    unfold t seamX0 a_c seamXD x0 b_c; grind
  have h3 : seamX0 r u ≤ seamXD r u := rat_min_le_right _ _
  unfold m_floor b_c g_c
  split <;> grind

end FoldSeparation
#print axioms FoldSeparation.separated
#print axioms FoldSeparation.cost
#print axioms FoldSeparation.common_floor
