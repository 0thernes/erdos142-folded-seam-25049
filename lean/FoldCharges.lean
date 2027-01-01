module
public import FoldPenalty

@[expose] public section
namespace FoldCharges
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
open FoldChart FoldRows FoldTableBridge FoldBranch FoldSeparation FoldPenalty FoldAngle

def Valid (r : Rat) := -14/1000 ≤ r ∧ r ≤ 22/1000
def endH (r : Rat) := min P_star (seamU r)
def up (r u : Rat) := 35/24-19*r/4-2*u
def down (u : Rat) := 51/20-4*u

theorem cuts {r : Rat} (hr : Valid r) :
    0 ≤ d r ∧ d r ≤ t r ∧ t r ≤ seamL r ∧ seamL r ≤ sw r ∧ sw r ≤ endH r ∧
    endH r ≤ seamU r ∧ seamU r ≤ 1 := by
  have ho := ordered hr.1 hr.2
  unfold endH; have hu : seamU r ≤ 1 := by unfold seamU seamL L0 b_c g_c; unfold Valid at hr; grind
  grind

theorem ranges {r u : Rat} (hr : Valid r) (hl : 0 ≤ u) (hu : u ≤ seamL r) :
    InStateI (seamX0 r u) ∧ InStateI (seamX1 u) ∧ seamX0 r u < p_star := by
  simp only [Valid,InStateI,seamX0,seamXD,x0,seamX1,a_c,ap_c,p_star,seamL,L0,b_c,g_c] at *
  grind

theorem high_range {r u : Rat} (hr : Valid r) (hl : seamL r ≤ u) (hu : u ≤ seamU r) :
    InStateI (seamY r u) := by
  simp only [Valid,InStateI,seamY,seamYV,seamC,c0,a_c,ap_c,b_c,g_c,L0,seamU,seamL] at *
  grind

theorem low0 {r u : Rat} (hr : Valid r) (hl : 0 ≤ u) (hu : u ≤ t r) :
    P_rat (seamX0 r u) - 0 ≤ D (lowM r u) (C_cap (seamX0 r u)) := by
  have h := ranges hr hl (Rat.le_trans hu (cuts hr).2.2.1)
  rw [common_floor hr.1 hr.2,ite_eq_left hu,sub0]; exact plain h.1 h.2.2

theorem low1 {r u : Rat} (hr : Valid r) (hl : t r ≤ u) (hu : u ≤ seamL r) :
    P_rat (seamX1 u) - fine ≤ D (lowM r u) (C_cap (seamX1 u)) := by
  have h := cuts hr
  have hh := ranges hr (by grind) hu
  have he : lowM r u = m_floor (seamX1 u) := by
    rw [common_floor hr.1 hr.2]
    split
    · simp only [Valid,t,seamX0,seamXD,x0,seamX1,a_c,ap_c,m_floor,b_c,g_c] at *
      grind
    · rfl
  rw [he]; exact FoldPenalty.all hh.2.1

theorem charge_first {r u : Rat} (hr : Valid r) (hl : 0 ≤ u) (hu : u ≤ d r) :
    P_rat (seamX1 u) - first ≤ D (lowM r u) (C_cap (seamX1 u)) := by
  have h := cuts hr
  have hh := ranges hr hl (by grind)
  have he : lowM r u = m_floor (a_c+2*u) := by
    rw [common_floor hr.1 hr.2,ite_eq_left (by grind : u ≤ t r),low_piece,ite_eq_left hu]
  apply subtract (M:=lowM r u) hh.2.1 _ (rat_le_max_right _ _) _ _ pre
  all_goals try rw [he]
  all_goals simp only [first,Valid,d,p_star,ZL,m_floor,seamX1,a_c,ap_c,g_c,b_c,lam] at * <;> grind

theorem charge_middle {r u : Rat} (hr : Valid r) (hl : d r ≤ u) (hu : u ≤ t r) :
    P_rat (seamX1 u) - middle ≤ D (lowM r u) (C_cap (seamX1 u)) := by
  have h := cuts hr
  have hh := ranges (u:=u) hr (by grind) (by grind)
  have he : lowM r u = m_floor (seamXD r u) := by
    rw [common_floor hr.1 hr.2,ite_eq_left hu]
    have hh0 : seamX0 r u = seamXD r u := by unfold seamX0 seamXD x0 a_c b_c; unfold d at hl; grind
    rw [hh0]
  apply subtract (M:=lowM r u) hh.2.1 _ (rat_le_max_right _ _) _ _ post
  all_goals try rw [he]
  all_goals simp only [middle,Valid,d,t,p_star,ZL,m_floor,seamXD,x0,seamX1,ap_c,g_c,b_c,lam] at * <;> grind

theorem charge_last {r u : Rat} (hr : Valid r) (hl : t r ≤ u) (hu : u ≤ seamL r) :
    P_rat (seamX0 r u) - last ≤ D (lowM r u) (C_cap (seamX0 r u)) := by
  have h := cuts hr
  have hh := ranges hr (by grind) hu
  have hn : 0 ≤ seamX0 r u ∧ 0 ≤ seamX1 u := by
    simp only [t,Valid,seamX0,seamXD,x0,seamX1,a_c,ap_c,b_c] at *; grind
  apply subtract (M:=lowM r u) hh.1 hh.2.2 (rat_le_max_left _ _) _ _ post
  all_goals simp only [last,lowM,ZL,m_floor,b_c,g_c,lam] at * <;> grind

end FoldCharges
#print axioms FoldCharges.charge_first
#print axioms FoldCharges.charge_middle
#print axioms FoldCharges.charge_last