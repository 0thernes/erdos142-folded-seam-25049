module
public import Std

@[expose] public section

/-
Exact integer primitive transport across a piecewise-affine ordinate.
The three components use the user's scaled primitive convention.
No division is performed. A split is certified by the cross-multiplied
interpolation relation (u+v)*t = v*y + u*z. Zero-width cases included.
-/

namespace FoldPrimitive

structure Prefix where
  S1 : Int
  S2 : Int
  S3 : Int

def step (s : Prefix) (w y z : Int) : Prefix :=
  ⟨s.S1+w*(y+z),
   s.S2+3*w*s.S1+w^2*(2*y+z),
   s.S3+4*w*s.S2+6*w^2*s.S1+w^3*(3*y+z)⟩

def residual (u v y t z : Int) : Int :=
  (u+v)*t-v*y-u*z

theorem zero_width (s : Prefix) (y z : Int) : step s 0 y z=s := by
  cases s
  simp [step]

/-- Stronger polynomial residual formula, even if interpolation fails. -/
theorem split_error1 (s : Prefix) (u v y t z : Int) :
    (step (step s u y t) v t z).S1-(step s (u+v) y z).S1 =
      residual u v y t z := by
  simp only [step,residual]
  grind

theorem split_error2 (s : Prefix) (u v y t z : Int) :
    (step (step s u y t) v t z).S2-(step s (u+v) y z).S2 =
      (u+2*v)*residual u v y t z := by
  simp only [step,residual]
  grind

theorem split_error3 (s : Prefix) (u v y t z : Int) :
    (step (step s u y t) v t z).S3-(step s (u+v) y z).S3 =
      (u^2+3*u*v+3*v^2)*residual u v y t z := by
  simp only [step,residual]
  grind

theorem prefix_ext (s t : Prefix)
    (h1 : s.S1=t.S1) (h2 : s.S2=t.S2) (h3 : s.S3=t.S3) : s=t := by
  cases s
  cases t
  simp_all

theorem split_exact (s : Prefix) (u v y t z : Int)
    (ht : (u+v)*t=v*y+u*z) :
    step (step s u y t) v t z=step s (u+v) y z := by
  have h : residual u v y t z=0 := by unfold residual; omega
  have h1 := split_error1 s u v y t z
  have h2 := split_error2 s u v y t z
  have h3 := split_error3 s u v y t z
  rw [h] at h1 h2 h3
  simp only [Int.mul_zero] at h2 h3
  apply prefix_ext
  · omega
  · omega
  · omega

/-- Degenerate widths imply the expected exact endpoint unless both
widths are zero; the split identity itself needs no such division. -/
theorem left_zero_interpolation {v y t z : Int}
    (hv : v≠0) (ht : (0+v)*t=v*y+0*z) : t=y := by
  have h : v*(t-y)=0 := by grind
  have hz := Int.mul_eq_zero.mp h
  omega

theorem right_zero_interpolation {u y t z : Int}
    (hu : u≠0) (ht : (u+0)*t=0*y+u*z) : t=z := by
  have h : u*(t-z)=0 := by grind
  have hz := Int.mul_eq_zero.mp h
  omega

/-- A nonnegative input segment makes each scaled primitive
nondecreasing, provided the previous lower primitives are nonnegative. -/
theorem nonnegative_step (s : Prefix) (w y z : Int)
    (hw : 0≤w) (hy : 0≤y) (hz : 0≤z)
    (hs1 : 0≤s.S1) (hs2 : 0≤s.S2) :
    s.S1≤(step s w y z).S1 ∧ s.S2≤(step s w y z).S2 ∧
      s.S3≤(step s w y z).S3 := by
  have hw2 : 0≤w^2 := Int.pow_nonneg hw
  have hw3 : 0≤w^3 := Int.pow_nonneg hw
  have h1 := Int.mul_nonneg hw (by omega : 0≤y+z)
  have h2a := Int.mul_nonneg (by omega : 0≤3*w) hs1
  have h2b := Int.mul_nonneg hw2 (by omega : 0≤2*y+z)
  have h3a := Int.mul_nonneg (by omega : 0≤4*w) hs2
  have h3b := Int.mul_nonneg (by omega : 0≤6*w^2) hs1
  have h3c := Int.mul_nonneg hw3 (by omega : 0≤3*y+z)
  simp only [step]
  omega

/-- Exact cell traversal on a list of width/left/right ordinates. -/
def advance (s : Prefix) : List (Int × Int × Int) → Prefix
  | [] => s
  | (w,y,z)::xs => advance (step s w y z) xs

theorem advance_append (s : Prefix) (xs ys : List (Int × Int × Int)) :
    advance s (xs++ys)=advance (advance s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨w,y,z⟩
    simpa only [List.cons_append,advance] using ih (step s w y z)

theorem split_in_list (s : Prefix) (before after : List (Int × Int × Int))
    (u v y t z : Int) (ht : (u+v)*t=v*y+u*z) :
    advance s (before++(u,y,t)::(v,t,z)::after)=
      advance s (before++(u+v,y,z)::after) := by
  rw [advance_append,advance_append]
  simp only [advance]
  rw [split_exact _ _ _ _ _ _ ht]

#print axioms zero_width
#print axioms split_error1
#print axioms split_error2
#print axioms split_error3
#print axioms prefix_ext
#print axioms split_exact
#print axioms left_zero_interpolation
#print axioms right_zero_interpolation
#print axioms nonnegative_step
#print axioms advance_append
#print axioms split_in_list

end FoldPrimitive
