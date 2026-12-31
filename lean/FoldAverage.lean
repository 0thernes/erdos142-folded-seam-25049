module
public import FoldAll

@[expose] public section

/-! Conditional parent/shift averaging on a fixed finite interval [0,N).
The shift index is an enumeration of R^(k*m) choices; row-hit identity
is an explicit input, not an asserted consequence of a continuous chart.
Uses FoldAll.finiteSelection (same-grid finite height-bin counting).
No interval cutting or additional factor two. -/
namespace FoldAverage
open IntervalCut

theorem total_add_pointwise (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem swapTotals (F : Nat → Nat → Nat) (S N : Nat) :
    total (fun s => total (F s) N) S =
      total (fun i => total (fun s => F s i) S) N := by
  induction S with
  | zero =>
    simp only [total]
    induction N with
    | zero => rfl
    | succ n ih => change 0 = total (fun _ => 0) n + 0; rw [← ih]
  | succ s ih =>
    simp only [total]
    rw [ih, total_add_pointwise]

theorem constantTotal (v N : Nat) :
    total (fun _ => v) N = N*v := by
  induction N with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Nat.succ_mul]

/-- One deterministic parent satisfies the shift-averaged count.
Row hit identity counts distinct indexed shifts, not necessarily distinct
parents. Every shift must map to a genuine 0/1 parent for later use. -/
theorem parentAverage (F : Nat → Nat → Nat) {S N U : Nat}
    (hS : 0<S) (hit : ∀ i<N, total (fun s => F s i) S = U) :
    ∃ s<S, N*U ≤ S*total (F s) N := by
  obtain ⟨s,hs,ha⟩ := average_witness (fun s => total (F s) N) hS
  have he : total (fun i => total (fun s => F s i) S) N =
      total (fun _ => U) N := total_congr _ _ N hit
  rw [swapTotals, he, constantTotal] at ha
  exact ⟨s,hs,ha⟩

/-- Each shift parent has a paid height and a covering list of at most
m*A^k*Q^2 bin keys.  Row-hit identity is the only averaging hypothesis.
The bound applies in the original interval, without any truncation. -/
theorem endpoint {N R k m U A Q : Nat}
    (hR : 0<R)
    (F : Nat → Nat → Nat) (H : Nat → Nat → Int)
    (w : Int) (hw : 0<w)
    (bs : Nat → List Int)
    (hit : ∀ i<N, total (fun s => F s i) (R^(k*m)) = U^m)
    (hf : ∀ s<R^(k*m), IsIndicator (F s))
    (hs : ∀ s<R^(k*m), Supported N (F s))
    (pay : ∀ s<R^(k*m), FoldAll.Pays N (F s) (H s) w)
    (hbs : ∀ s<R^(k*m), bs s ≠ [])
    (cov : ∀ s<R^(k*m), ∀ i<N, F s i=1 → C4cHeight.bin w (H s i) ∈ bs s)
    (hkeys : ∀ s<R^(k*m), (bs s).length ≤ m*A^k*Q^2) :
    ∃ G, IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N*U^m ≤ R^(k*m)*m*A^k*Q^2*total G N := by
  obtain ⟨s,hs0,ha⟩ := parentAverage F (Nat.pow_pos hR) hit
  obtain ⟨G,hGi,hGs,hGa,hsel⟩ := FoldAll.finiteSelection
    (F s) (hf s hs0) (hs s hs0) (H s) w hw (pay s hs0)
    (bs s) (hbs s hs0) (cov s hs0)
  refine ⟨G,hGi,hGs,hGa,?_⟩
  calc
    _ ≤ R^(k*m)*total (F s) N := ha
    _ ≤ R^(k*m)*((bs s).length * total G N) := Nat.mul_le_mul_left _ hsel
    _ ≤ R^(k*m)*((m*A^k*Q^2)*total G N) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hkeys s hs0))
    _ = _ := by ac_rfl

/-- Rotation by an integer tick offset a on Z/R preserves a sum.
This is an exact one-coordinate shift hit count (no equidistribution premise). -/
theorem rotationTotal (f : Nat → Nat) {R a : Nat} (_hR : 0<R) (ha : a≤R) :
    total (fun q => f ((q+a)%R)) R = total f R := by
  have he : R-a+a=R := by omega
  have hh : a+(R-a)=R := by omega
  calc
    _ = total (fun q => f ((q+a)%R)) (R-a+a) := by rw [he]
    _ = total (fun q => f ((q+a)%R)) (R-a) +
      total (fun i => f (((R-a+i)+a)%R)) a := total_add _ _ _
    _ = total (fun q => f (a+q)) (R-a) + total f a := by
      congr 1
      · apply total_congr
        intro i hi
        rw [Nat.mod_eq_of_lt (by omega : i+a<R), Nat.add_comm i a]
      · apply total_congr
        intro i hi
        rw [show R-a+i+a=R+i by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i<R)]
    _ = total f (a+(R-a)) := by rw [total_add]; omega
    _ = total f R := by rw [hh]

/-- q+1/8 on the normalized grid has tick offset R/8 if 8 divides R.
For a grid not divisible by 8 the normalized shift may be off-grid, and
this theorem intentionally does not assert equivalence. -/
theorem eighthShiftTotal (f : Nat → Nat) {R : Nat} (hR : 0<R) (_h8 : 8∣R) :
    total (fun q => f ((q+R/8)%R)) R = total f R :=
  rotationTotal f hR (Nat.div_le_self R 8)

/-- Multiplication may be moved outside a finite natural sum. -/
theorem total_mul_left (a : Nat) (f : Nat → Nat) (N : Nat) :
    total (fun i => a*f i) N = a*total f N := by
  induction N with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.mul_add]

/-- A product of independently indexed block hits.  At stage j the
jth block uses the next mixed-radix digit.  This is not a claim that the
actual folded chart block tests factor or that their hit count is U. -/
def blockHit (D : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | j+1, s => f j (s % D) * blockHit D f j (s / D)

theorem independentBlockHits {D U : Nat} (hD : 0<D)
    (f : Nat → Nat → Nat) (m : Nat)
    (h : ∀ j<m, total (f j) D=U) :
    total (blockHit D f m) (D^m)=U^m := by
  induction m with
  | zero => simp [blockHit,total]
  | succ m ih =>
    have hm := ih (fun j hj => h j (by omega))
    rw [Nat.pow_succ, total_blocks]
    have hv : ∀ i < D^m, total (fun r => blockHit D f (m+1) (i*D+r)) D =
        total (fun r => f m r * blockHit D f m i) D := by
      intro i hi
      apply total_congr
      intro r hr
      simp only [blockHit]
      rw [Nat.mul_comm i D, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hD,
        Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [total_congr _ _ _ hv]
    have hsum : ∀ i < D^m, total (fun r => f m r * blockHit D f m i) D =
        U*blockHit D f m i := by
      intro i hi
      rw [total_congr _ (fun r => blockHit D f m i * f m r) D
        (fun r hr => Nat.mul_comm _ _), total_mul_left, h m (by omega), Nat.mul_comm]
    rw [total_congr _ _ _ hsum, total_mul_left, hm, Nat.pow_succ, Nat.mul_comm]

/-- Range-to-keys conversion for nonnegative integer heights.
L is a count of bins, not a bound on raw heights unless w=1. -/
theorem boundedKeys {L : Nat} {w h : Int} (hw : 0<w)
    (hh : 0≤h ∧ h<(L:Int)*w) :
    C4cHeight.bin w h ∈ (List.range L).map Int.ofNat := by
  have nn : 0≤h/w := Int.ediv_nonneg hh.1 (by omega)
  have lt : h/w<(L:Int) := (Int.ediv_lt_iff_lt_mul hw).mpr hh.2
  unfold C4cHeight.bin
  exact List.mem_map.mpr ⟨(h/w).toNat, List.mem_range.mpr ((Int.toNat_lt nn).mpr lt),
    Int.toNat_of_nonneg nn⟩

theorem endpointBounded {N R k m U A Q : Nat}
    (hR : 0<R) (hL : 0<m*A^k*Q^2)
    (F : Nat → Nat → Nat) (H : Nat → Nat → Int)
    (w : Int) (hw : 0<w)
    (hit : ∀ i<N, total (fun s => F s i) (R^(k*m)) = U^m)
    (hf : ∀ s<R^(k*m), IsIndicator (F s))
    (hs : ∀ s<R^(k*m), Supported N (F s))
    (pay : ∀ s<R^(k*m), FoldAll.Pays N (F s) (H s) w)
    (rangeH : ∀ s<R^(k*m), ∀ i<N, F s i=1 →
      0≤H s i ∧ H s i<((m*A^k*Q^2:Nat):Int)*w) :
    ∃ G, IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N*U^m ≤ R^(k*m)*m*A^k*Q^2*total G N := by
  let L := m*A^k*Q^2
  let bs := (List.range L).map Int.ofNat
  have hb : bs.length=L := by simp [bs]
  have hne : bs≠[] := by
    intro e
    rw [e] at hb
    simp at hb
    exact (Nat.ne_of_gt hL) hb.symm
  apply endpoint hR F H w hw (fun _ => bs) hit hf hs pay
  · intro s hi
    exact hne
  · intro s hi i hn hfi
    exact boundedKeys hw (rangeH s hi i hn hfi)
  · intro s hi
    exact Nat.le_of_eq hb

#print axioms boundedKeys
#print axioms endpointBounded
#print axioms total_mul_left
#print axioms independentBlockHits
#print axioms rotationTotal
#print axioms eighthShiftTotal
#print axioms total_add_pointwise
#print axioms swapTotals
#print axioms constantTotal
#print axioms parentAverage
#print axioms endpoint
end FoldAverage
