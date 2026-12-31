module
public import Std

@[expose] public section

/-! Pivot arithmetic for rational triangular charts. All scales are integers.
No appeal to coprimality of the mesh and the digit base. -/
namespace FoldGrid
theorem multipleEarlier {u v T t : Int} (eq : u-v=T*t) :
    u % T = v % T := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [eq, Int.mul_emod_right]

theorem pivotRemainder {u v T sigma Q t : Int}
    (hT : T=sigma*Q) (he : u-v=sigma*t) (hn : ¬Q ∣ t) :
    ∃ r : Int, u%T - v%T=sigma*r ∧ ¬ Q ∣ r := by
  refine ⟨t-Q*(u/T-v/T), ?_, ?_⟩
  · have eu := Int.emod_add_mul_ediv u T
    have ev := Int.emod_add_mul_ediv v T
    rw [Int.mul_sub, ← Int.mul_assoc, ← hT, Int.mul_sub, ← he]
    omega
  · intro h
    apply hn
    obtain ⟨z,hz⟩ := h
    exact ⟨z+(u/T-v/T), by rw [Int.mul_add]; omega⟩

theorem diagonalNonzero {Q a r b c : Int}
    (hq : Q=1+a*c) (hr : ¬ Q ∣ r) : a*r+Q*b ≠ 0 := by
  intro h
  apply hr
  refine ⟨r+c*b, ?_⟩
  have h1 : Q*r=r+(a*r)*c := by rw [hq]; grind
  have h2 : a*r= -(Q*b) := by omega
  rw [Int.mul_add,h1,h2]
  grind

theorem gapAtPivot {Q a r b c sigma dx dp : Int}
    (hQ : Q=1+a*c) (hr : ¬ Q ∣ r) (hs : 0<sigma)
    (hdx : dx=sigma*r) (hp : dp=a*dx+(sigma*Q)*b) :
    sigma ≤ dp ∨ sigma ≤ -dp := by
  have hn := diagonalNonzero (b:=b) hQ hr
  have id : dp=sigma*(a*r+Q*b) := by rw [hp,hdx];grind
  by_cases h : 0<a*r+Q*b
  · left
    have hpos := Int.mul_le_mul_of_nonneg_left (show 1≤a*r+Q*b by omega) (show 0≤sigma by omega)
    rw [Int.mul_one] at hpos
    omega
  · right
    have hneg := Int.mul_le_mul_of_nonneg_left (show a*r+Q*b≤ -1 by omega) (show 0≤sigma by omega)
    rw [Int.mul_neg, Int.mul_one] at hneg
    omega

theorem buildBase {a D : Int} (ha : a ∣ D) (l : Nat) :
    ∃ c : Int, 1+D*2^l=1+a*c := by
  obtain ⟨v,h⟩ := ha
  exact ⟨v*2^l,by rw [h,Int.mul_assoc]⟩
end FoldGrid
#print axioms FoldGrid.multipleEarlier
#print axioms FoldGrid.pivotRemainder
#print axioms FoldGrid.diagonalNonzero
#print axioms FoldGrid.gapAtPivot
#print axioms FoldGrid.buildBase
