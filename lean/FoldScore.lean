module
public import Std

@[expose] public section

/-
Integer-cleared quadratic prefix score for shifted nonnegative phases.
A physical q shifted by +1/8 is represented by p≥0 with 0≤p≤H*T.
The physical stop and gap hypotheses are explicit; this file proves only
score arithmetic and the compositional propagation of such certificates.
-/

namespace FoldScore

def radix (J H : Int) : Int := 4*J^2*H^2+1
def digit (J p : Int) : Int := 4*J^2*p^2
def score (J H : Int) (p : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => radix J H * score J H p k + digit J (p k)

def defect (x y z : Int) : Int := x+z-2*y

theorem sq_nonneg (x : Int) : 0≤x^2 := by
  by_cases hx : 0≤x
  · have h := Int.mul_nonneg hx hx
    simpa [Int.pow_succ] using h
  · have hn : 0≤-x := by omega
    have h := Int.mul_nonneg hn hn
    have he : (-x)*(-x)=x^2 := by grind
    rwa [he] at h

theorem sq_bound (x A : Int) (hlo : -A≤x) (hhi : x≤A) : x^2≤A^2 := by
  have hp : 0≤(A-x)*(A+x) := Int.mul_nonneg (by omega) (by omega)
  have he : (A-x)*(A+x)=A^2-x^2 := by grind
  rw [he] at hp
  omega

theorem radix_ge_one (J H : Int) : 1≤radix J H := by
  have h := Int.mul_nonneg (sq_nonneg J) (sq_nonneg H)
  unfold radix
  grind

theorem digit_bound {J H T p : Int} (hp0 : 0≤p) (hp : p≤H*T) :
    0≤digit J p ∧ digit J p≤(radix J H-1)*T^2 := by
  have hn : 0≤4*J^2 := by have hh := sq_nonneg J; omega
  have hs := sq_bound p (H*T) (by omega) hp
  have h0 := Int.mul_nonneg hn (sq_nonneg p)
  have hb := Int.mul_le_mul_of_nonneg_left hs hn
  have he : 4*J^2*(H*T)^2=(radix J H-1)*T^2 := by
    unfold radix
    grind
  rw [he] at hb
  exact ⟨h0,hb⟩

/-- Exact prefix range: no assumption on the sign of J is needed. -/
theorem score_bound {J H T : Int} (p : Nat → Int) (k : Nat)
    (hp : ∀ i<k, 0≤p i ∧ p i≤H*T) :
    0≤score J H p k ∧ score J H p k≤(radix J H^k-1)*T^2 := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    obtain ⟨h0,hb⟩ := ih (fun i hi => hp i (by omega))
    obtain ⟨h1,h2⟩ := hp k (by omega)
    obtain ⟨hd0,hdb⟩ := digit_bound (J:=J) h1 h2
    have hA : 0≤radix J H := by have h := radix_ge_one J H; omega
    have hmul0 := Int.mul_nonneg hA h0
    have hmul := Int.mul_le_mul_of_nonneg_left hb hA
    have he : radix J H*((radix J H^k-1)*T^2)+(radix J H-1)*T^2 =
        (radix J H^(k+1)-1)*T^2 := by
      rw [Int.pow_succ]
      grind
    constructor
    · simp only [score]
      omega
    · simp only [score]
      rw [← he]
      omega

theorem quadratic_defect {x y z e : Int} (he : e=x+z-2*y) :
    2*(x^2+z^2-2*y^2)=(x-z)^2+4*e*y+e^2 := by
  subst e
  grind

theorem digit_defect_identity {J x y z e : Int} (he : e=x+z-2*y) :
    defect (digit J x) (digit J y) (digit J z) =
      2*J^2*((x-z)^2+4*e*y+e^2) := by
  have h := quadratic_defect he
  have hm := congrArg (fun d : Int => 2*J^2*d) h
  unfold digit defect
  grind

theorem nonnegative_digit_defect {J x y z e : Int}
    (he : e=x+z-2*y) (he0 : 0≤e) (hy : 0≤y) :
    0≤defect (digit J x) (digit J y) (digit J z) := by
  rw [digit_defect_identity he]
  have hJ := sq_nonneg J
  have hxy := sq_nonneg (x-z)
  have he2 := sq_nonneg e
  have hprod := Int.mul_nonneg he0 hy
  have hsum : 0≤(x-z)^2+4*e*y+e^2 := by grind
  exact Int.mul_nonneg (by omega) hsum

/-- Signed alternatives are equivalent to |J*(x-z)|≥S for S≥0. -/
theorem gap_pays {J S x y z : Int} (he : x+z=2*y) (hS : 0≤S)
    (hgap : S≤J*(x-z) ∨ S≤J*(z-x)) :
    2*S^2≤defect (digit J x) (digit J y) (digit J z) := by
  have hz : (0:Int)=x+z-2*y := by omega
  rw [digit_defect_identity hz]
  have heq : 2*J^2*((x-z)^2+4*0*y+0^2)=2*(J*(x-z))^2 := by grind
  rw [heq]
  rcases hgap with hg|hg
  · have h := sq_bound S (J*(x-z)) (by omega) hg
    omega
  · have h := sq_bound S (J*(z-x)) (by omega) hg
    have hh : (J*(z-x))^2=(J*(x-z))^2 := by grind
    rw [hh] at h
    omega

/-- Positive wrap e=H*T pays a full 2*T² under J,H≥1, y,T≥0. -/
theorem wrap_pays {J H T x y z : Int}
    (hJ : 1≤J) (hH : 1≤H) (hT : 0≤T) (hy : 0≤y)
    (he : H*T=x+z-2*y) :
    2*T^2≤defect (digit J x) (digit J y) (digit J z) := by
  rw [digit_defect_identity he]
  have hHT := Int.mul_le_mul_of_nonneg_right hH hT
  have he0 : 0≤H*T := by omega
  have hJHT := Int.mul_le_mul_of_nonneg_right hJ he0
  have hc : T≤J*(H*T) := by omega
  have hsq := sq_bound T (J*(H*T)) (by omega) hc
  have hp := Int.mul_nonneg he0 hy
  have hx := sq_nonneg (x-z)
  have hsum : (H*T)^2≤(x-z)^2+4*(H*T)*y+(H*T)^2 := by grind
  have hfac : 0≤2*J^2 := by have h := sq_nonneg J; omega
  have hprod := Int.mul_le_mul_of_nonneg_left hsum hfac
  have hiden : 2*J^2*(H*T)^2=2*(J*(H*T))^2 := by grind
  rw [hiden] at hprod
  omega

theorem score_defect_step (J H : Int) (pX pY pZ : Nat → Int) (k : Nat) :
    defect (score J H pX (k+1)) (score J H pY (k+1)) (score J H pZ (k+1)) =
      radix J H * defect (score J H pX k) (score J H pY k) (score J H pZ k) +
      defect (digit J (pX k)) (digit J (pY k)) (digit J (pZ k)) := by
  simp only [score,defect]
  grind

/-- Once a full stop is attained, ANY next bounded slot preserves it,
even if that slot has negative defect. -/
theorem stopped_step {J H T : Int} (pX pY pZ : Nat → Int) (k : Nat)
    (hstop : 2*T^2≤defect (score J H pX k) (score J H pY k) (score J H pZ k))
    (hx : 0≤pX k ∧ pX k≤H*T)
    (hy : 0≤pY k ∧ pY k≤H*T)
    (hz : 0≤pZ k ∧ pZ k≤H*T) :
    2*T^2≤defect (score J H pX (k+1)) (score J H pY (k+1)) (score J H pZ (k+1)) := by
  rw [score_defect_step]
  have hA := radix_ge_one J H
  have hA0 : 0≤radix J H := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hstop hA0
  obtain ⟨hx0,_⟩ := digit_bound (J:=J) hx.1 hx.2
  obtain ⟨_,hyb⟩ := digit_bound (J:=J) hy.1 hy.2
  obtain ⟨hz0,_⟩ := digit_bound (J:=J) hz.1 hz.2
  have he : radix J H*(2*T^2)-2*((radix J H-1)*T^2)=2*T^2 := by grind
  unfold defect at *
  omega

/-- The arbitrary bounded suffix is allowed to contain negative defects. -/
theorem stopped_suffix {J H T : Int} (pX pY pZ : Nat → Int) (k n : Nat)
    (hstop : 2*T^2≤defect (score J H pX k) (score J H pY k) (score J H pZ k))
    (hb : ∀ i, k≤i → i<k+n → (0≤pX i ∧ pX i≤H*T) ∧
      (0≤pY i ∧ pY i≤H*T) ∧ (0≤pZ i ∧ pZ i≤H*T)) :
    2*T^2≤defect (score J H pX (k+n)) (score J H pY (k+n)) (score J H pZ (k+n)) := by
  induction n with
  | zero => simpa using hstop
  | succ n ih =>
    have hprior := ih (fun i hi hj => hb i hi (by omega))
    obtain ⟨hx,hy,hz⟩ := hb (k+n) (by omega) (by omega)
    exact stopped_step pX pY pZ (k+n) hprior hx hy hz

/-- Nonnegative digit excess maintains every nonnegative earlier gap. -/
theorem nonnegative_step {J H M : Int} (pX pY pZ : Nat → Int) (k : Nat)
    (hM : 0≤M)
    (hp : M≤defect (score J H pX k) (score J H pY k) (score J H pZ k))
    (hd : 0≤defect (digit J (pX k)) (digit J (pY k)) (digit J (pZ k))) :
    M≤defect (score J H pX (k+1)) (score J H pY (k+1)) (score J H pZ (k+1)) := by
  rw [score_defect_step]
  have hA := radix_ge_one J H
  have hm := Int.mul_le_mul_of_nonneg_right hA hM
  have hp' := Int.mul_le_mul_of_nonneg_left hp (by omega : 0≤radix J H)
  omega

theorem nonnegative_suffix {J H M : Int} (pX pY pZ : Nat → Int) (k n : Nat)
    (hM : 0≤M)
    (hp : M≤defect (score J H pX k) (score J H pY k) (score J H pZ k))
    (hd : ∀ i, k≤i → i<k+n → 0≤defect (digit J (pX i)) (digit J (pY i)) (digit J (pZ i))) :
    M≤defect (score J H pX (k+n)) (score J H pY (k+n)) (score J H pZ (k+n)) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have hprior := ih (fun i hi hj => hd i hi (by omega))
    exact nonnegative_step pX pY pZ (k+n) hM hprior (hd (k+n) (by omega) (by omega))

/-- A prefix of nonnegative raw excess and nonnegative middle phases
has nonnegative score defect. -/
theorem prefix_nonnegative {J H : Int} (pX pY pZ : Nat → Int) (k : Nat)
    (h : ∀ i<k, 0≤pY i ∧ 0≤pX i+pZ i-2*pY i) :
    0≤defect (score J H pX k) (score J H pY k) (score J H pZ k) := by
  have h0 : 0≤defect (score J H pX 0) (score J H pY 0) (score J H pZ 0) := by simp [score,defect]
  simpa using nonnegative_suffix pX pY pZ 0 k (by omega : (0:Int)≤0) h0
    (fun i _ hi => nonnegative_digit_defect rfl (h i (by omega)).2 (h i (by omega)).1)

/-- A paid slot after a nonnegative prefix attains the stated gap. -/
theorem paid_step {J H M : Int} (pX pY pZ : Nat → Int) (k : Nat)
    (hp : 0≤defect (score J H pX k) (score J H pY k) (score J H pZ k))
    (hd : M≤defect (digit J (pX k)) (digit J (pY k)) (digit J (pZ k))) :
    M≤defect (score J H pX (k+1)) (score J H pY (k+1)) (score J H pZ (k+1)) := by
  rw [score_defect_step]
  have hA := radix_ge_one J H
  have hp' := Int.mul_nonneg (by omega : 0≤radix J H) hp
  omega

/-- A common one-eighth period shift preserves the excess exactly.
The interval bounds remain explicit, to prevent hiding phase geometry. -/
theorem shift_eighth {N s qX qY qZ pX pY pZ : Int}
    (_hs : 8*s=N) (hx : pX=qX+s) (hy : pY=qY+s) (hz : pZ=qZ+s) :
    pX+pZ-2*pY=qX+qZ-2*qY := by omega

/-- Integrated stop at a positive full-period wrap, arbitrary later suffix. -/
theorem full_wrap_prefix_stop {J H T : Int} (pX pY pZ : Nat → Int) (k n : Nat)
    (hJ : 1≤J) (hH : 1≤H) (hT : 0≤T)
    (hpre : ∀ i<k, 0≤pY i ∧ 0≤pX i+pZ i-2*pY i)
    (hy : 0≤pY k) (he : H*T=pX k+pZ k-2*pY k)
    (hb : ∀ i, k+1≤i → i<k+1+n → (0≤pX i ∧ pX i≤H*T) ∧
      (0≤pY i ∧ pY i≤H*T) ∧ (0≤pZ i ∧ pZ i≤H*T)) :
    2*T^2≤defect (score J H pX (k+1+n)) (score J H pY (k+1+n))
      (score J H pZ (k+1+n)) := by
  have h0 := prefix_nonnegative (J:=J) (H:=H) pX pY pZ k hpre
  have h1 := wrap_pays hJ hH hT hy he
  have hs := paid_step pX pY pZ k h0 h1
  exact stopped_suffix pX pY pZ (k+1) n hs hb

/-- Integrated stop at a zero-excess slot whose endpoint separation pays
the full period threshold; later slots may have arbitrary signs. -/
theorem full_gap_prefix_stop {J H T : Int} (pX pY pZ : Nat → Int) (k n : Nat)
    (hT : 0≤T)
    (hpre : ∀ i<k, 0≤pY i ∧ 0≤pX i+pZ i-2*pY i)
    (he : pX k+pZ k=2*pY k)
    (hgap : T≤J*(pX k-pZ k) ∨ T≤J*(pZ k-pX k))
    (hb : ∀ i, k+1≤i → i<k+1+n → (0≤pX i ∧ pX i≤H*T) ∧
      (0≤pY i ∧ pY i≤H*T) ∧ (0≤pZ i ∧ pZ i≤H*T)) :
    2*T^2≤defect (score J H pX (k+1+n)) (score J H pY (k+1+n))
      (score J H pZ (k+1+n)) := by
  have h0 := prefix_nonnegative (J:=J) (H:=H) pX pY pZ k hpre
  have h1 := gap_pays he hT hgap
  have hs := paid_step pX pY pZ k h0 h1
  exact stopped_suffix pX pY pZ (k+1) n hs hb

/-- No-stop gap sigma pays 2*sigma^2 when later slots have nonnegative
raw excess and nonnegative middle phase. Unlike the full-stop
threshold, a smaller gap cannot tolerate arbitrary negative suffixes. -/
theorem no_stop_gap_suffix {J H sigma : Int} (pX pY pZ : Nat → Int) (k n : Nat)
    (hsigma : 0≤sigma)
    (hpre : ∀ i<k, 0≤pY i ∧ 0≤pX i+pZ i-2*pY i)
    (he : pX k+pZ k=2*pY k)
    (hgap : sigma≤J*(pX k-pZ k) ∨ sigma≤J*(pZ k-pX k))
    (hb : ∀ i, k+1≤i → i<k+1+n → 0≤pY i ∧ 0≤pX i+pZ i-2*pY i) :
    2*sigma^2≤defect (score J H pX (k+1+n)) (score J H pY (k+1+n))
      (score J H pZ (k+1+n)) := by
  have h0 := prefix_nonnegative (J:=J) (H:=H) pX pY pZ k hpre
  have h1 := gap_pays he hsigma hgap
  have hs := paid_step pX pY pZ k h0 h1
  have h2 : 0≤2*sigma^2 := by have h := sq_nonneg sigma; omega
  exact nonnegative_suffix pX pY pZ (k+1) n h2 hs
    (fun i hi hj => nonnegative_digit_defect rfl (hb i hi hj).2 (hb i hi hj).1)

#print axioms sq_nonneg
#print axioms sq_bound
#print axioms radix_ge_one
#print axioms digit_bound
#print axioms score_bound
#print axioms quadratic_defect
#print axioms digit_defect_identity
#print axioms nonnegative_digit_defect
#print axioms gap_pays
#print axioms wrap_pays
#print axioms score_defect_step
#print axioms stopped_step
#print axioms stopped_suffix
#print axioms nonnegative_step
#print axioms nonnegative_suffix
#print axioms prefix_nonnegative
#print axioms paid_step

#print axioms shift_eighth
#print axioms full_wrap_prefix_stop
#print axioms full_gap_prefix_stop
#print axioms no_stop_gap_suffix

end FoldScore
