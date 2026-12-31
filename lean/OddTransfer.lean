module
public import FoldScale
public import FoldAverage

@[expose] public section

/-! Shift count below the row-hit identity. Includes signed-step separation
and the odd-base conditional finite all-length conclusion. -/
namespace OddTransfer
open IntervalCut
open FoldScale (s Q)

theorem oddGap {M t : Int} {e : Nat} (hM : 1 < M) (odd : M % 2 = 1)
    (ht : M^e ∣ t) (hn : ¬ M^(e+1) ∣ t) (k : Nat) (q : Int) :
    M^e ≤ ((2^(k+1)*t - q*M^(e+1)).natAbs : Int) :=
  LeastColumn.gap hM odd ht hn k q

theorem rowsLower (F : Nat → Nat) {L U N : Nat}
    (h : ∀ i<N, L ≤ F i * U) : N*L ≤ total F N * U := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    rw [Nat.succ_mul, total, Nat.add_mul]
    exact Nat.add_le_add hh (h n (by omega))

theorem averageLower (F : Nat → Nat → Nat) {S N L U : Nat}
    (hS : 0<S)
    (hit : ∀ i<N, S*L ≤ total (fun j => F j i) S * U) :
    ∃ j<S, N*L ≤ total (F j) N * U := by
  obtain ⟨j,hj,avg⟩ := average_witness (fun j => total (F j) N) hS
  rw [FoldAverage.swapTotals] at avg
  refine ⟨j,hj,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hS
  calc
    _ = N*(S*L) := by ac_rfl
    _ ≤ total (fun i => total (fun j => F j i) S) N * U := rowsLower _ hit
    _ ≤ (S*total (F j) N) * U := Nat.mul_le_mul_right _ avg
    _ = _ := Nat.mul_assoc _ _ _

theorem acceptedEndpoint {N t S J : Nat}
    (_hN : 0 < N) (_ht : 0 < t) (hS : 0 < S)
    (_capacity : N ≤ 2^(1020*s^2*t^2))
    (F : Nat → Nat → Nat) (H : Nat → Nat → Int)
    (w : Int) (hw : 0<w)
    (hit : ∀ i<N, S*58063^(s*(51*t)) ≤
      total (fun j => F j i) S * 100000^(s*(51*t)))
    (hf : ∀ j<S, IsIndicator (F j))
    (hs : ∀ j<S, Supported N (F j))
    (pay : ∀ j<S, FoldAll.Pays N (F j) (H j) w)
    (pos : 0<J*(51*t)*Q t^2)
    (ran : ∀ j<S, ∀ i<N, F j i=1 →
      0≤H j i ∧ H j i<((J*(51*t)*Q t^2:Nat):Int)*w) :
    ∃ G, IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J*t*2^(80*s*t)*total G N := by
  obtain ⟨j,hj,hd⟩ := averageLower F hS hit
  let L := J*(51*t)*Q t^2
  let bs := (List.range L).map Int.ofNat
  have hb : bs.length = L := by simp [bs]
  have hn : bs ≠ [] := by
    intro he
    rw [he] at hb
    exact (Nat.ne_of_gt pos) hb.symm
  obtain ⟨G,gi,gs,ga,hg⟩ := FoldAll.finiteSelection (F j) (hf j hj) (hs j hj)
    (H j) w hw (pay j hj) bs hn (fun i hi h => FoldAverage.boundedKeys hw (ran j hj i hi h))
  rw [hb] at hg
  exact ⟨G,gi,gs,ga,FoldScale.endpoint hd hg⟩

end OddTransfer
#print axioms OddTransfer.oddGap
#print axioms OddTransfer.rowsLower
#print axioms OddTransfer.averageLower
#print axioms OddTransfer.acceptedEndpoint
