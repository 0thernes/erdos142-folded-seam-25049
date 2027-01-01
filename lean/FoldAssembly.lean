module
public import FoldCount
public import FoldPayPivot
public import BinaryBound

@[expose] public section
namespace FamilyJ
open FoldChart FoldScale FoldRows IntervalCut

theorem family_of_block (h : FoldProduct.Single) : FoldEnvelope.Family J_budget := by
  intro t N ht _ hN
  refine ⟨B^(s*(51*t)),familyF t N,familyH t,1,Nat.pow_pos B_pos,by decide,
    FoldProduct.family_hits h t N, ?_, ?_, FoldPayPivot.family_pays t N ht hN, ?_⟩
  · exact fun j _ => familyF_indicator t N j
  · exact fun j _ => familyF_supported t N j
  · exact fun j _ i hi => familyH_range t N j i ht hi

variable {P R S : Rat → Rat} {D : Rat → Rat → Rat}

theorem family_of_rows (c : Rows P D R S) : FoldEnvelope.Family J_budget :=
  family_of_block (FoldCount.block c)

theorem everyLength_of_rows (c : Rows P D R S) (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N :=
  FoldEnvelope.everyLength J_budget_pos (family_of_rows c) N hn

theorem eventual_of_rows (c : Rows P D R S) (N : Nat)
    (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N :=
  FoldBinary.eventual J_budget_pos (family_of_rows c) N large

end FamilyJ
#check FamilyJ.family_of_rows
#check FamilyJ.everyLength_of_rows
#check FamilyJ.eventual_of_rows
#print axioms FamilyJ.family_of_block
#print axioms FamilyJ.family_of_rows
#print axioms FamilyJ.everyLength_of_rows
#print axioms FamilyJ.eventual_of_rows
