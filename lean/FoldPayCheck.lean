module
public import FoldBand
public import FoldMassFormula

@[expose] public section
namespace FoldPayCheck
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup FoldProbe FoldChart FoldBranch FoldMassFormula FoldBand

def diff (tr : SegTree) (na da nb db : Int) (k : Q) : Bool :=
  let a := probe tr na da
  let b := probe tr nb db
  a.1 && b.1 && rLt k (rSub b.2.2 a.2.2)

theorem diff_ok {tr : SegTree} (ht : Correct tr evalRawRat)
    {na da nb db : Int} {k : Q} {x y w : Rat}
    (hx : point na da = x) (hy : point nb db = y)
    (hk : Represents k w) (h : diff tr na da nb db k = true) :
    w < raw y - raw x := by
  simp only [diff,Bool.and_eq_true] at h
  rw [← hx,← hy]
  exact hk.lt (((ht _ _ h.1.2).2).sub (ht _ _ h.1.1).2) h.2

def tree := buildSegTree buildBlocks.1 dummy
theorem tree_ok : Correct tree evalRawRat := probe_spec lookup_cover

def outerTerms (tr : SegTree) : Bool :=
  diff tr (-271) 750 479 750 (2*(3769531118+6),10000000000) &&
  diff tr (-208) 750 434 750 (4*(1666218619+6),10000000000)

def hnum (j : Nat) : Int := -448 + 18*((j:Int)+1)
def atR (tr : SegTree) (j k : Nat) : Bool :=
  let n := hnum j
  diff tr (-43*32000+200*n) (300*32000) (17*32000-1425*n) (300*32000)
    (2*(3629*(k:Int)+6250*6),6250*10000000000)

def checks (tr : SegTree) : Nat → List Nat → Bool
  | _,[] => true
  | j,k::ks => atR tr j k && checks tr (j+1) ks

theorem extract {tr : SegTree} (ks : List Nat) (i j k : Nat)
    (h : checks tr i ks = true) (hk : ks[j]? = some k) : atR tr (i+j) k = true := by
  induction ks generalizing i j with
  | nil => simp at hk
  | cons x xs ih =>
    rw [checks,Bool.and_eq_true] at h
    cases j with
    | zero => simp at hk; subst k; exact h.1
    | succ j =>
      rw [show i+(j+1) = (i+1)+j by omega]
      exact ih _ _ h.2 (by simpa using hk)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem outer_terms_ok : outerTerms tree = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem restricted_ok : checks tree 0 FoldWitness.restricted = true := by decide +kernel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem gets_L {x y k : Rat} (h : 2*(k+6*eta) < raw (ZL y)-raw (ZL x)) :
    k ≤ G y - G x - 6*eta := by
  unfold G U1_rat; unfold raw at h; grind

theorem gets_H {x y k : Rat} (h : 4*(k+6*eta) < raw (ZH x)-raw (ZH y)) :
    k ≤ H y - H x - 6*eta := by
  unfold H U1_rat; unfold raw at h; grind

theorem direct_pay :
    pay 3769531118 ≤ G (486/1000) - G (-d1) - 6*eta := by
  have h := (Bool.and_eq_true_iff.mp outer_terms_ok).1
  have hh := diff_ok tree_ok (x:=ZL (-d1)) (y:=ZL (486/1000)) (w:=2*(pay 3769531118+6*eta))
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel,by decide +kernel⟩ h
  exact gets_L hh

theorem high_pay :
    pay 1666218619 ≤ H (736/1000) - H (522/1000) - 6*eta := by
  have h := (Bool.and_eq_true_iff.mp outer_terms_ok).2
  have hh := diff_ok tree_ok (x:=ZH (736/1000)) (y:=ZH (522/1000)) (w:=4*(pay 1666218619+6*eta))
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel,by decide +kernel⟩ h
  exact gets_H hh

def endR (j : Nat) : Rat := 736/1000 + (j:Rat)*dh + dh

theorem atR_spec {j k : Nat} (hk : FoldWitness.restricted[j]? = some k) :
    pay k ≤ R (endR j) := by
  have h := extract _ 0 j k restricted_ok hk
  rw [Nat.zero_add] at h
  unfold atR at h
  dsimp only at h
  have hh := diff_ok tree_ok (x:=ZL (j_c - 2*g_c*(endR j-3/4)))
      (y:=ZL (H_c-2*b_c*(endR j-3/4))) (w:=2*(lam*pay k+6*eta))
      (by unfold point hnum ZL j_c g_c endR dh; push_cast; grind)
      (by unfold point hnum ZL H_c b_c endR dh; push_cast; grind)
      ⟨by dsimp only; decide +kernel, by unfold toRat pay lam eta; dsimp only; push_cast; grind⟩ h
  unfold R G U1_rat lam; unfold raw lam at hh; grind

end FoldPayCheck
#print axioms FoldPayCheck.direct_pay
#print axioms FoldPayCheck.high_pay
#print axioms FoldPayCheck.atR_spec
