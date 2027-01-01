module
public import FoldCount
public import FoldSpline

@[expose] public section
namespace FoldBranch
open FoldChart FoldMass FoldRat FoldScale FoldGridSum FoldDiscrepancy FoldRows FoldTableBridge FoldSpline

def Lower (f : Rat → Rat) (v : Rat) : Prop :=
  ∀ c, Scale c → ∀ z, (B:Rat)*v ≤ rtotal (fun j => f (grid c z j)) B

theorem Lower.weaken {f g : Rat → Rat} {u v : Rat}
    (h : Lower f u) (hl : v ≤ u) (hg : ∀ y, f y ≤ g y) : Lower g v := by
  intro c hc z
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt bpos))
    (Rat.le_trans (h c hc z) (rtotal_mono _ _ _ (fun j _ => hg _)))

theorem Lower.add {f g : Rat → Rat} {u v : Rat}
    (h : Lower f u) (k : Lower g v) : Lower (fun y => f y + g y) (u+v) := by
  intro c hc z
  rw [rtotal_add_pointwise, Rat.mul_add]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (h c hc z)) (Rat.add_le_add_left.mpr (k c hc z))

theorem Lower.row {f : Rat → Rat} {u v : Rat} (h : Lower f u) (hv : lam*v ≤ u) : Row f v := by
  intro c hc z
  rw [Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt bpos)) (h c hc z)

def piece (f : Rat → Rat) (lo a b y : Rat) :=
  let q := liftFrom lo y
  if a+eta < q ∧ q < b-eta then f q else 0

structure Primitive (f U : Rat → Rat) (a b : Rat) (asc : Bool) : Prop where
  nn : ∀ q, a ≤ q → q ≤ b → 0 ≤ f q
  inc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → U y - U x ≤ y-x
  slope : ∀ q x y, a ≤ q → q ≤ b → a ≤ x → x ≤ y → y ≤ b →
      (if asc then y ≤ q else q ≤ x) → U y - U x ≤ f q * (y-x)

theorem Primitive.restrict {f U : Rat → Rat} {a b l r : Rat} {asc : Bool}
    (p : Primitive f U a b asc) (hl : a ≤ l) (hr : r ≤ b) : Primitive f U l r asc :=
  ⟨fun q hq hq' => p.nn q (Rat.le_trans hl hq) (Rat.le_trans hq' hr),
   fun x y hx hxy hy => p.inc x y (Rat.le_trans hl hx) hxy (Rat.le_trans hy hr),
   fun q x y hq hq' hx hxy hy => p.slope q x y (Rat.le_trans hl hq) (Rat.le_trans hq' hr)
      (Rat.le_trans hl hx) hxy (Rat.le_trans hy hr)⟩

private theorem trim_arith {a b u v T : Rat} (hl : u-a ≤ eta) (hr : b-v ≤ eta)
    (h : (B:Rat)*(v-u)-2 ≤ T) : (B:Rat)*(b-a-3*eta) ≤ T := by
  rw [bval] at h ⊢; unfold eta at *; grind

theorem piece_lower {f U : Rat → Rat} {lo a b : Rat} {asc : Bool}
    (p : Primitive f U a b asc) (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b) :
    Lower (piece f lo a b) (U b - U a - 3*eta) := by
  let g := fun q => if a+eta < q ∧ q < b-eta then f q else (0:Rat)
  have nn (q : Rat) : 0 ≤ g q := by
    dsimp only [g]; split
    · exact p.nn q (by unfold eta at *; grind) (by unfold eta at *; grind)
    · exact Rat.le_refl
  intro c hc z
  have he : 0 < eta := by unfold eta; grind
  by_cases h : a+eta ≤ b-eta
  · have l : lo ≤ a+eta := by grind
    have r : b-eta ≤ lo+1 := by grind
    have h1 := p.inc a (a+eta) Rat.le_refl (by grind) (by grind)
    have h2 := p.inc (b-eta) b (by grind) (by grind) Rat.le_refl
    apply trim_arith (u:=U (a+eta)) (v:=U (b-eta)) (by grind) (by grind)
    apply discrepancy g U lo _ _ asc l r h nn _ _ c z hc
    · intro x y hx hxy hy
      exact p.inc x y (by grind) hxy (by grind)
    · intro q x y hq hq' hx hxy hy hor
      dsimp only [g]; rw [ite_eq_left ⟨hq,hq'⟩]
      exact p.slope q x y (by grind) (by grind) (by grind) hxy (by grind) hor
  · have h0 := rtotal_mono (fun _ => 0) (fun j => piece f lo a b (grid c z j)) B (fun j _ => nn _)
    rw [rtotal_const, Rat.mul_zero] at h0
    have hi := p.inc a b Rat.le_refl hab Rat.le_refl
    refine Rat.le_trans ?_ h0
    rw [bval]; grind

def paidPiece (P Z : Rat → Rat) (lo a b y : Rat) :=
  piece (fun q => safe P (Z q)) lo a b y

theorem safe_split {P Z U : Rat → Rat} {a b lo t : Rat} {asc : Bool}
    (p : Primitive (fun q => P (Z q)) U a b asc) (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b)
    (cut : ∀ q, q < t-eta ∨ t+eta < q → returnOk 4 (Z q) = true) :
    Lower (paidPiece P Z lo a b) (U b - U a - 6*eta) := by
  let m := clip a b t
  have hm : a ≤ m ∧ m ≤ b := by unfold m clip; grind
  have e : 0 < eta := by unfold eta; grind
  have h1 := piece_lower (p.restrict Rat.le_refl hm.2) ha (Rat.le_trans hm.2 hb) hm.1
  have h2 := piece_lower (p.restrict hm.1 Rat.le_refl) (Rat.le_trans ha hm.1) hb hm.2
  apply (h1.add h2).weaken (by grind)
  intro y
  let q := liftFrom lo y
  have hs : (a+eta < q ∧ q < m-eta) ∨ (m+eta < q ∧ q < b-eta) →
      returnOk 4 (Z q) = true := by
    intro h; apply cut; unfold m clip at h; grind
  have hN : a+eta < q ∧ q < b-eta → 0 ≤ P (Z q) := by
    intro h; exact p.nn q (by grind) (by grind)
  unfold paidPiece piece safe
  dsimp only
  change (if a+eta < q ∧ q < m-eta then P (Z q) else 0) +
    (if m+eta < q ∧ q < b-eta then P (Z q) else 0) ≤
    if a+eta < q ∧ q < b-eta then (if returnOk 4 (Z q) then P (Z q) else 0) else 0
  grind

def G (q : Rat) := U1_rat (ZL q) / 2
def H (q : Rat) := -U1_rat (ZH q) / 4

theorem primL {a b : Rat} (ha : -1/12 ≤ a) :
    Primitive (fun q => P_rat (ZL q)) G a b true := by
  have ok (x : Rat) (h : a ≤ x) : -11/20 ≤ ZL x := by unfold ZL; grind
  constructor
  · intro q h _
    exact Rat.le_of_lt (P_rat_bounds (ok q h)).1
  · intro x y hx hxy _
    have hm : ZL x ≤ ZL y := by unfold ZL; grind
    have h := (U1_rat_antideriv (ok _ hx) hm).2
    have hu := Rat.mul_le_mul_of_nonneg_right (P_rat_bounds (ok y (Rat.le_trans hx hxy))).2
      (show 0 ≤ ZL y-ZL x by grind)
    have d : ZL y-ZL x = 2*(y-x) := by unfold ZL; grind
    rw [d] at hu h
    unfold G; grind
  · intro q x y _ _ hx hxy _ hor
    change y ≤ q at hor
    have hm : ZL x ≤ ZL y := by unfold ZL; grind
    have h := (U1_rat_antideriv (ok _ hx) hm).2
    have hu := Rat.mul_le_mul_of_nonneg_right (P_rat_mono (ok y (Rat.le_trans hx hxy))
      (show ZL y ≤ ZL q by unfold ZL; grind)) (show 0 ≤ ZL y-ZL x by grind)
    have d : ZL y-ZL x = 2*(y-x) := by unfold ZL; grind
    rw [d] at hu h
    unfold G; grind

theorem primH {a b : Rat} (hb : b ≤ 3/4) :
    Primitive (fun q => P_rat (ZH q)) H a b false := by
  have ok (x : Rat) (h : x ≤ b) : -11/20 ≤ ZH x := by unfold ZH; grind
  constructor
  · intro q _ h
    exact Rat.le_of_lt (P_rat_bounds (ok q h)).1
  · intro x y _ hxy hy
    have hm : ZH y ≤ ZH x := by unfold ZH; grind
    have h := (U1_rat_antideriv (ok _ hy) hm).2
    have hu := Rat.mul_le_mul_of_nonneg_right (P_rat_bounds (ok x (Rat.le_trans hxy hy))).2
      (show 0 ≤ ZH x-ZH y by grind)
    have d : ZH x-ZH y = 4*(y-x) := by unfold ZH; grind
    rw [d] at hu h
    unfold H; grind
  · intro q x y _ _ _ hxy hy hor
    change q ≤ x at hor
    have hm : ZH y ≤ ZH x := by unfold ZH; grind
    have h := (U1_rat_antideriv (ok _ hy) hm).2
    have hu := Rat.mul_le_mul_of_nonneg_right (P_rat_mono (ok x (Rat.le_trans hxy hy))
      (show ZH x ≤ ZH q by unfold ZH; grind)) (show 0 ≤ ZH x-ZH y by grind)
    have d : ZH x-ZH y = 4*(y-x) := by unfold ZH; grind
    rw [d] at hu h
    unfold H; grind

theorem direct {lo a b : Rat} (hl : -1/12 ≤ a) (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b) :
    Lower (paidPiece P_rat ZL lo a b) (G b - G a - 6*eta) := by
  apply safe_split (t := (p_star+1/3)/2) (primL hl) ha hb hab
  intro q h
  simp only [returnOk,show 4 ≥ 4 by decide, ↓reduceIte,decide_eq_true_eq]
  unfold ZL eta at *; grind

theorem reflected {lo a b : Rat} (hu : b ≤ 3/4) (ha : lo ≤ a) (hb : b ≤ lo+1) (hab : a ≤ b) :
    Lower (paidPiece P_rat ZH lo a b) (H b - H a - 6*eta) := by
  apply safe_split (t := (8/3-p_star)/4) (primH hu) ha hb hab
  intro q h
  simp only [returnOk,show 4 ≥ 4 by decide, ↓reduceIte,decide_eq_true_eq]
  unfold ZH eta at *; grind

def ordinaryMass (M C : Rat) :=
  G (max M (min (M+1/2) C)) - G M + (H (max (M+1/2) C) - H (M+1/2))

theorem split_ord (P : Rat → Rat) (M C y : Rat) :
    paidPiece P ZL M M (max M (min (M+1/2) C)) y +
    paidPiece P ZH M (M+1/2) (max (M+1/2) C) y = ord P M C y := by
  unfold paidPiece piece ord
  dsimp only
  have h : 0 < eta := by unfold eta; grind
  grind

theorem ordinary_lower {M C : Rat} (hl : -1/12 ≤ M) (hh : M ≤ 11/240) (hu : C ≤ 3/4) :
    Lower (ord P_rat M C) (ordinaryMass M C - 12*eta) := by
  have l := direct (lo:=M) (b:=max M (min (M+1/2) C)) hl Rat.le_refl (by grind) (by grind)
  have r := reflected (lo:=M) (a:=M+1/2) (b:=max (M+1/2) C) (by grind) (by grind) (by grind) (by grind)
  apply (l.add r).weaken (by unfold ordinaryMass; grind)
  intro y; rw [split_ord]; exact Rat.le_refl

def D (M C : Rat) := (ordinaryMass M C - 12*eta)/lam

theorem forced (M C : Rat) (hl : -1/12 ≤ M) (hh : M ≤ 11/240) (hu : C ≤ 3/4) :
    Row (ord P_rat M C) (D M C) := by
  apply (ordinary_lower hl hh hu).row
  unfold D lam; grind

def R (q : Rat) :=
  (G (H_c-2*b_c*(q-3/4)) - G (j_c-2*g_c*(q-3/4)) - 6*eta)/lam

theorem restrict_row (q : Rat) (h : 736/1000+eta < q ∧ q < 754/1000-eta) :
    Row (restricted P_rat q) (R q) := by
  let a := j_c-2*g_c*(q-3/4)
  let b := H_c-2*b_c*(q-3/4)
  have ok : -1/12 ≤ a ∧ b ≤ a+1 ∧ a ≤ b := by
    unfold a b j_c g_c H_c b_c; unfold eta at h; grind
  have hr := direct ok.1 Rat.le_refl ok.2.1 ok.2.2
  have eq : restricted P_rat q = paidPiece P_rat ZL a a b := by
    funext y; simp only [restricted,paidPiece,piece,a,b,decide_eq_true_eq]
  rw [eq]
  apply hr.row
  unfold R a b lam; grind

end FoldBranch
#print axioms FoldBranch.safe_split
#print axioms FoldBranch.ordinary_lower
#print axioms FoldBranch.forced
#print axioms FoldBranch.restrict_row
