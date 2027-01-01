module
public import FoldConcave

@[expose] public section
namespace FoldOrdinary
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup FoldProbe FoldChart FoldCell FoldBranch FoldMassFormula FoldRows FoldMass

theorem residual (cert : allCells buildBlocks.1 = true) {p : Rat} (hp : InStateI p) (ht : p < p_star) :
    1/1000000 < ordinaryMass (m_floor p) (C_cap p) - lam * P_rat p := by
  have low : X x_min_tick ≤ p := by rw [Xmin]; exact hp.1
  have up : p < X E_tick := by rw [show X E_tick = 1 by decide +kernel]; unfold p_star at ht; grind
  obtain ⟨s,hs,hfit⟩ := lookup_cover.cover p low up
  have hl : s.x0 < p_star_tick := by
    apply Classical.byContradiction; intro h
    have hm := Xle (show p_star_tick ≤ s.x0 by omega)
    rw [Xstar] at hm
    exact Rat.not_lt.mpr (Rat.le_trans hm hfit.1) ht
  exact FoldConcave.interior hfit hs (sound lookup_cover cert s hs hl)

theorem from_cells (cert : allCells buildBlocks.1 = true) (p : Rat) (hp : InStateI p)
    (ht : p < p_star) : Row (ord P_rat (m_floor p) (C_cap p)) (P_rat p) := by
  have h := residual cert hp ht
  apply (ordinary_lower (m_floor_ge hp) (m_floor_le hp) (C_cap_le p)).row
  unfold eta; grind

end FoldOrdinary
#print axioms FoldOrdinary.from_cells
