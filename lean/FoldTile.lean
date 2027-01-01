module
public import FoldRect

@[expose] public section
namespace FoldTile
open FoldChart FoldMass FoldRat FoldScale FoldGridSum FoldDiscrepancy FoldRows FoldBranch FoldAngle FoldRect FoldBand

def K : Nat := 8192
def t (i : Nat) : Rat := (i:Rat)/8192
def offset (z : Bool) : Rat := if z then 0 else 1
def edge (z : Bool) (i : Nat) := (t i + offset z)/2
def value (l h : Rat) (z : Bool) (i : Nat) := cash l h (t i) (t (i+1)) z
def weight : Rat := 1/16384-2/100000000000001
def tiles (l h : Rat) (z : Bool) (n : Nat) (v : Rat) : Rat :=
  rtotal (fun i => value l h z i * window (edge z i) (edge z (i+1)) v) n

theorem step (z : Bool) (i : Nat) : edge z (i+1) = edge z i + 1/16384 := by
  unfold edge t; push_cast; grind

theorem bounds (z : Bool) {i : Nat} (hi : i ≤ K) :
    0 ≤ edge z i ∧ edge z i ≤ 1 ∧ edge z 0 ≤ edge z i := by
  have hl : 0 ≤ (i:Rat) := Rat.natCast_nonneg
  have hu : (i:Rat) ≤ 8192 := by unfold K at hi; exact_mod_cast hi
  unfold edge t offset; push_cast; split <;> grind

theorem guard_tiles {l h q : Rat} (d : Domain l h (q-1/2))
    (hq : 486/1000+eta < q ∧ q < 522/1000-eta) (z : Bool) (n : Nat) (v : Rat) :
    tiles l h z n v ≤
      if edge z 0 < v ∧ v < edge z n then singleSheet D (q-1/2) (2*v-offset z) z else 0 := by
  have hn := sheet_nn hq (2*v-offset z) z
  induction n with
  | zero => simp only [tiles,rtotal]; split <;> grind
  | succ n ih =>
    have he := step z n
    have hl : edge z 0 ≤ edge z n := by
      have h0 : 0 ≤ (n:Rat) := Rat.natCast_nonneg
      unfold edge t; push_cast; grind
    change tiles l h z n v + value l h z n * window (edge z n) (edge z (n+1)) v ≤ _
    unfold window
    split
    · rename_i hh
      have hp : value l h z n ≤ singleSheet D (q-1/2) (2*v-offset z) z := by
        apply cash_bound d hq <;> unfold edge at hh <;> grind
      rw [Rat.mul_one]; grind
    · rw [Rat.mul_zero]; grind

private theorem glue {x y a b v : Rat} (h0 : x ≤ if 0 < v ∧ v < 1/2 then a else 0)
    (h1 : y ≤ if 1/2 < v ∧ v < 1 then b else 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x+y ≤ if v < 1/2 then a else b := by grind

theorem combined {l h q : Rat} (d : Domain l h (q-1/2))
    (hq : 486/1000+eta < q ∧ q < 522/1000-eta) (v : Rat) :
    tiles l h true K v + tiles l h false K v ≤ sheetValue D (q-1/2) v := by
  have h0 := guard_tiles d hq true K v
  have h1 := guard_tiles d hq false K v
  rw [show edge true 0 = 0 by decide +kernel,show edge true K = 1/2 by decide +kernel,
      show offset true = 0 by rfl,sub0] at h0
  rw [show edge false 0 = 1/2 by decide +kernel,show edge false K = 1 by decide +kernel,
      show offset false = 1 by rfl] at h1
  have h2 := sheet_nn hq (2*v) true
  have h3 := sheet_nn hq (2*v-1) false
  exact glue h0 h1 h2 h3

theorem grid_lower (l h : Rat) (z : Bool) (n : Nat) (hn : n ≤ K) :
    Lower (fun y => tiles l h z n (liftFrom 0 y)) (rtotal (value l h z) n * weight) := by
  induction n with
  | zero =>
    intro c hc x
    simp only [tiles,rtotal,rtotal_const]; grind
  | succ n ih =>
    have he := step z n
    have h0 := bounds z hn
    have h1 := bounds z (show n ≤ K by omega)
    have hw : Lower (fun y => value l h z n * window (edge z n) (edge z (n+1)) (liftFrom 0 y))
        (value l h z n * weight) := by
      intro c hc x
      have hh := interval 0 (edge z n) (edge z (n+1)) h1.1 (by grind) (by grind) c x hc
      have h2 : (B:Rat)*weight = (B:Rat)*(edge z (n+1) - edge z n)-2 := by
        rw [bval]; unfold weight; grind
      rw [rtotal_mul_left, Rat.mul_comm (value l h z n), ← Rat.mul_assoc, h2, Rat.mul_comm _ (value l h z n)]
      exact Rat.mul_le_mul_of_nonneg_left hh (cash_nn _ _ _ _ _)
    rw [rtotal,Rat.add_mul]
    exact (ih (by omega)).add hw

def award (l h : Rat) :=
  rtotal (value l h true) K * weight + rtotal (value l h false) K * weight

theorem one_bin {l h q w : Rat} (d : Domain l h (q-1/2))
    (hq : 486/1000+eta < q ∧ q < 522/1000-eta) (hu : lam*w ≤ award l h) :
    Row (angular D q) w := by
  have g := (grid_lower l h true K (Nat.le_refl _)).add (grid_lower l h false K (Nat.le_refl _))
  have h0 : Row (fun y => sheetValue D (q-1/2) (liftFrom 0 y)) w :=
    (g.weaken Rat.le_refl (fun y => combined d hq (liftFrom 0 y))).row hu
  intro a ha x
  have eq (i : Nat) :
      angular D q (grid a x i) =
      sheetValue D (q-1/2) (liftFrom 0 (grid a (x-origin (q-1/2)) i)) := by
    rw [sheet_formula]
    unfold unfolded grid liftFrom
    rw [Rat.zero_add,sub0]; congr 2; grind
  simp only [eq]
  exact h0 a ha _

end FoldTile
#print axioms FoldTile.combined
#print axioms FoldTile.grid_lower
#print axioms FoldTile.one_bin