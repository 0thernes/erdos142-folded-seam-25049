module
public import FoldOrdinary
public import FoldCellCheck
public import FoldAssembly

@[expose] public section
namespace FoldLocal
open FoldChart FoldTableBridge FoldSpline FoldRows FoldMass FoldCell FoldBranch

theorem ord_residual_rat {p : Rat} (hp : InStateI p) (ht : p < p_star) :
    1/1000000 < ordinaryMass (m_floor p) (C_cap p) - lam * P_rat p :=
  FoldOrdinary.residual checked_cells hp ht

theorem ordinary_row (p : Rat) (hp : InStateI p) (ht : p < p_star) :
    Row (ord P_rat (m_floor p) (C_cap p)) (P_rat p) :=
  FoldOrdinary.from_cells checked_cells p hp ht

def Seam (S : Rat → Rat) := ∀ q, 486/1000+eta < q ∧ q < 522/1000-eta → Row (angular D q) (S q)
def Outer (S : Rat → Rat) := Row (enlarged P_rat R S) 1

theorem rows {S : Rat → Rat} (hs : Seam S) (ho : Outer S) : Rows P_rat D R S :=
  ⟨fun _ h => (P_rat_bounds h.1).2,
    P_rat_one_of_ge_p_star (by decide +kernel),ordinary_row,forced,restrict_row,hs,ho⟩

theorem family_of_seam {S : Rat → Rat} (hs : Seam S) (ho : Outer S) :
    FoldEnvelope.Family J_budget := FamilyJ.family_of_rows (rows hs ho)

end FoldLocal
#print axioms FoldLocal.ord_residual_rat
#print axioms FoldLocal.ordinary_row
#print axioms FoldLocal.rows
#print axioms FoldLocal.family_of_seam
