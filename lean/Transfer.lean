module
public import Cut
public import HeightBins
public import LeastColumn

@[expose] public section


namespace FiniteTransfer
open IntervalCut LeastColumn
open C4cHeight (bin countBin largeDefect)

/-- A phase separation statement with a single column and all dyadic multipliers.
    D is the number of columns, and e is the zero-based witness index. -/
def AtColumn (M : Nat) (e a b c : Nat) : Prop :=
  (∀ i ≤ e, ∀ r : Int, num M i a r = num M i b r ∧ num M i c r = num M i b r) ∧
  ∀ (r : Int) (k : Nat) (q : Int),
    (M:Int)^e ≤ ((2^k*(num M (e+1) c r - num M (e+1) a r) -
      q*(M:Int)^(e+1)).natAbs : Int)

theorem find_column (M D a b c : Nat) (hm : 1 < M) (odd : (M:Int)%2=1)
    (hac : a<c) (hap : a+c=2*b) (hc : c<M^D) :
    ∃ e<D, AtColumn M e a b c := by
  let t : Int := (c:Int)-b
  have hp : 0<t := by unfold t; omega
  have ha : (b:Int)-t = a := by unfold t; omega
  have hz : (b:Int)+t = c := by unfold t; omega
  have sm : (t.natAbs : Int) < (M:Int)^D := by
    rw [Int.natAbs_of_nonneg (by omega : 0≤t), ← Int.natCast_pow]
    unfold t; omega
  obtain ⟨e,he,_,_,early,gap⟩ :=
    least_column M D t (by omega) odd (by omega) sm
  refine ⟨e,he,?_,?_⟩
  · intro i hi r
    simpa only [ha,hz] using early i hi b r
  · intro r k q
    simpa only [ha,hz] using gap b r k q

/-- This is the remaining geometric hypothesis. Nothing assumes a bin is AP-free. -/
def Pays (M D : Nat) (f : Nat → Nat) (H : Nat → Int) (w : Int) : Prop :=
  ∀ a b c e : Nat, a<c → a+c=2*b → c<M^D →
    f a=1 → f b=1 → f c=1 → e<D → AtColumn M e a b c →
      largeDefect w (H a) (H b) (H c)

def layer (f : Nat → Nat) (H : Nat → Int) (w l : Int) (i : Nat) : Nat :=
  if f i=1 ∧ bin w (H i)=l then 1 else 0

theorem layer_iff {f : Nat → Nat} {H : Nat → Int} {w l : Int} {i : Nat} :
    layer f H w l i = 1 ↔ f i = 1 ∧ bin w (H i) = l := by simp [layer]

theorem layer_free {M D : Nat} {f : Nat → Nat} {H : Nat → Int} {w : Int}
    (hm : 1 < M) (odd : (M:Int)%2=1) (fs : Supported (M^D) f)
    (hw : 0<w) (pay : Pays M D f H w) (l : Int) :
    IntervalCut.APFree (layer f H w l) := by
  intro a b c hac hap aa bb cc
  obtain ⟨fa,ea⟩ := layer_iff.mp aa
  obtain ⟨fb,eb⟩ := layer_iff.mp bb
  obtain ⟨fc,ec⟩ := layer_iff.mp cc
  have hc : c<M^D := by
    apply Classical.byContradiction
    intro h
    have := fs c (by omega)
    omega
  obtain ⟨e,he,hcol⟩ := find_column M D a b c hm odd hac hap hc
  exact C4cHeight.same_bin_excludes_large_defect w (H a) (H b) (H c) hw
     (ea.trans eb.symm) (ec.trans eb.symm) (pay a b c e hac hap hc fa fb fc he hcol)

def labels (f : Nat → Nat) (H : Nat → Int) (w : Int) : Nat → List Int
  | 0 => []
  | n+1 => if f n=1 then bin w (H n) :: labels f H w n else labels f H w n

theorem length_labels (f : Nat → Nat) (H : Nat → Int) (w : Int)
    (hf : IsIndicator f) (n : Nat) : (labels f H w n).length = total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := hf n
    by_cases e : f n=1
    · simp [labels,total,e,ih]
    · have z : f n=0 := by omega
      simp [labels,total,z,ih]

theorem count_labels (f : Nat → Nat) (H : Nat → Int) (w l : Int) (n : Nat) :
    countBin l (labels f H w n) = total (layer f H w l) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases e : f n=1 <;> by_cases t : bin w (H n)=l <;>
      simp [labels,layer,total,countBin,e,t,ih]

theorem covered (f : Nat → Nat) (H : Nat → Int) (w : Int) (bs : List Int) (n : Nat)
    (h : ∀ i<n, f i=1 → bin w (H i) ∈ bs) :
    ∀ b ∈ labels f H w n, b ∈ bs := by
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    intro b hb
    by_cases e : f n=1
    · simp only [labels, ite_eq_left e, List.mem_cons] at hb
      rcases hb with he | hn
      · exact he.symm ▸ h n (by omega) e
      · exact prev b hn
    · simp only [labels, ite_eq_right e] at hb
      exact prev b hb

/-- Complete finite implication, including multiplicities and an arbitrary-N cut.
    P=M^D; if one has a parent of density rho, this yields at least
    N*rho/(2*bs.length) points, on [0,N). -/
theorem transfer {M D N : Nat} (hm : 1<M) (odd : (M:Int)%2=1)
    (hn : 0<N) (hcap : N≤M^D) (f : Nat → Nat)
    (hf : IsIndicator f) (hs : Supported (M^D) f) (H : Nat → Int)
    (w : Int) (hw : 0<w) (pay : Pays M D f H w)
    (bs : List Int) (hbs : bs ≠ []) (cov : ∀ i<M^D, f i=1 → bin w (H i) ∈ bs) :
    ∃ g, IsIndicator g ∧ Supported N g ∧ IntervalCut.APFree g ∧
      N * total f (M^D) ≤ (2 * M^D * bs.length) * total g N := by
  obtain ⟨l,_,hl⟩ := C4cHeight.finite_bin_average bs (labels f H w (M^D)) hbs
    (covered f H w bs (M^D) cov)
  rw [length_labels f H w hf, count_labels] at hl
  have hli : IsIndicator (layer f H w l) := by
    intro i
    unfold layer
    split <;> omega
  have hls : Supported (M^D) (layer f H w l) := by
    intro i hi
    simp [layer,hs i hi]
  obtain ⟨k,hg,hsg,ha,count⟩ :=
    cube_slice (layer f H w l) hn hcap hli hls (layer_free hm odd hs hw pay l)
  refine ⟨_,hg,hsg,ha,?_⟩
  calc
    _ ≤ N * (bs.length * total (layer f H w l) (M^D)) := Nat.mul_le_mul_left _ hl
    _ = bs.length * (N * total (layer f H w l) (M^D)) := by rw [Nat.mul_left_comm]
    _ ≤ bs.length * (2 * M^D * total (cut (layer f H w l) N k) N) :=
      Nat.mul_le_mul_left _ count
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm bs.length]

#print axioms find_column
#print axioms layer_free
#print axioms length_labels
#print axioms count_labels
#print axioms covered
#print axioms transfer

/-- Finite estimate with an explicit integer-tick height budget. The
    statement does not assert the existence of the parent or the height. -/
theorem bounded_transfer {M D N : Nat} (hm : 1<M) (odd : (M:Int)%2=1)
    (hn : 0<N) (hcap : N≤M^D) (f : Nat → Nat)
    (hf : IsIndicator f) (hs : Supported (M^D) f) (H : Nat → Int)
    (w : Int) (hw : 0<w) (pay : Pays M D f H w)
    (A : Nat)
    (rangeH : ∀ i<M^D, f i=1 → 0 ≤ H i ∧ H i < ((A*D*M^2+1:Nat):Int)*w) :
    ∃ g, IsIndicator g ∧ Supported N g ∧ IntervalCut.APFree g ∧
      N * total f (M^D) ≤ (2 * M^D * (A*D*M^2+1)) * total g N := by
  let L := A*D*M^2+1
  let bs := (List.range L).map Int.ofNat
  have hl : bs.length = L := by simp [bs]
  have hnbs : bs ≠ [] := by
    intro e
    rw [e] at hl
    simp [L] at hl
  have cv : ∀ i < M^D, f i = 1 → bin w (H i) ∈ bs := by
    intro i hi hf0
    obtain ⟨h0,h1⟩ := rangeH i hi hf0
    have nn : 0 ≤ H i / w := Int.ediv_nonneg h0 (by omega)
    have lt : H i / w < (L:Int) := (Int.ediv_lt_iff_lt_mul hw).mpr h1
    apply List.mem_map.mpr
    exact ⟨(H i / w).toNat, List.mem_range.mpr ((Int.toNat_lt nn).mpr lt),
      Int.toNat_of_nonneg nn⟩
  have h := transfer hm odd hn hcap f hf hs H w hw pay bs hnbs cv
  rw [hl] at h
  exact h

#print axioms bounded_transfer
end FiniteTransfer
