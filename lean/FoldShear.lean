module
public import Std

@[expose] public section


namespace FoldShear

/-- All phase coordinates in integer ticks of a common period N. -/
theorem negative_u_branches {N L U u1 u2 u3 : Int}
    (_hN : 0<N) (_hL : 0<L) (hcap : 2*L≤N)
    (hU : 2*U=N+L) (h1 : 0<u1) (h3 : 0<u3)
    (hmid : u2<U) (hneg : u1+u3=2*u2-N) :
    u1<L ∧ u3<L ∧ L<u2 ∧ 2*u2>N := by omega

/-- Equal-r clipped low endpoints plus high midpoint. k is a common
nonnegative slope; products with all phases use a common clearing scale. -/
theorem clipped_signed_sum {N k a a' u1 u2 u3 X0 X1 Y : Int}
    (hneg : u1+u3=2*u2-N)
    (h0 : X0≤a+k*u1) (h1 : X1≤a'+k*u3)
    (hy : Y≤ -a-a'-k*(2*u2-N)) : X0+X1+Y≤0 := by
  have h : k*(u1+u3)=k*(2*u2-N) := congrArg (fun q => k*q) hneg
  have he : k*u1+k*u3=k*(2*u2-N) := by
    rw [← Int.mul_add]; exact h
  omega

/-- Parity from a lifted theta-AP and shared affine r. The wrap multiples
k1,k2,k3 of the theta phases and n of the AP are exact signed integers. -/
theorem negative_u_opposite_sheets {N K u1 u2 u3 e1 e2 e3 t1 t2 t3 k1 k2 k3 n : Int}
    (hN : 0<N)
    (he1 : e1=0 ∨ e1=1) (he2 : e2=0 ∨ e2=1) (he3 : e3=0 ∨ e3=1)
    (hu : u1+u3-2*u2= -N)
    (ht1 : 2*t1=K+u1+N*e1+2*N*k1)
    (ht2 : 2*t2=K+u2+N*e2+2*N*k2)
    (ht3 : 2*t3=K+u3+N*e3+2*N*k3)
    (hap : t1+t3-2*t2=N*n) : e1+e3=1 := by
  have h : N*(e1+e3-2*e2-1+2*k1+2*k3-4*k2-2*n)=0 := by grind
  have hz := Int.mul_eq_zero.mp h
  have hc : e1+e3-2*e2-1+2*k1+2*k3-4*k2-2*n=0 := by omega
  omega

/-- Equal-u tie forces the two endpoint sheet labels to coincide. -/
theorem equal_u_same_endpoint_sheet {N K u e1 e2 e3 t1 t2 t3 k1 k2 k3 n : Int}
    (hN : 0<N)
    (he1 : e1=0 ∨ e1=1) (he2 : e2=0 ∨ e2=1) (he3 : e3=0 ∨ e3=1)
    (ht1 : 2*t1=K+u+N*e1+2*N*k1)
    (ht2 : 2*t2=K+u+N*e2+2*N*k2)
    (ht3 : 2*t3=K+u+N*e3+2*N*k3)
    (hap : t1+t3-2*t2=N*n) : e1=e3 := by
  have h : N*(e1+e3-2*e2+2*k1+2*k3-4*k2-2*n)=0 := by grind
  have hz := Int.mul_eq_zero.mp h
  have hc : e1+e3-2*e2+2*k1+2*k3-4*k2-2*n=0 := by omega
  omega

/-- Raw uncut L/H states. R represents the common b*r product
after scale clearing. All constant thirds are cleared. -/
theorem raw_seam_sum {N x0 c0 kap R u1 u2 u3 x1 x3 y : Int}
    (hk : 3*(x0+c0+kap)=2*N)
    (h1 : x1=x0+u1+2*R) (h3 : x3=x0+u3+2*R)
    (hy : 3*y=6*c0-12*R-6*u2-N)
    (hu : u1+u3=2*u2-N) : x1+x3+y= -2*kap := by omega

/-- Recursion beta_next=kap*beta after common period scale clearing. -/
theorem seam_shear_zero {N kap beta betaNext x1 x3 y : Int}
    (hs : x1+x3+y= -2*kap) (hb : N*betaNext=kap*beta) :
    2*N*betaNext+beta*(x1+x3+y)=0 := by
  rw [hs]
  grind

/-- Parent raw states for equal r: twice L plus once H cancels r.
Here qL,qH stand for the raw parent-state terms in the shear. -/
theorem raw_parent_sum {N r qL qH : Int}
    (hL : 3*qL=2*N+6*r) (hH : 3*qH=2*N-12*r) :
    2*qL+qH=2*N := by omega

/-- All three raw shear additions sum to zero under the beta recurrence. -/
theorem full_shear_zero {N kap beta betaNext qL qH x1 x3 y : Int}
    (hq : 2*qL+qH=2*N)
    (hs : x1+x3+y= -2*kap) (hb : N*betaNext=kap*beta) :
    (betaNext*qL+beta*x1)+(betaNext*qL+beta*x3)+
      (betaNext*qH+beta*y)=0 := by
  have h := seam_shear_zero hs hb
  have he : (betaNext*qL+beta*x1)+(betaNext*qL+beta*x3)+
      (betaNext*qH+beta*y) = betaNext*(2*qL+qH)+beta*(x1+x3+y) := by grind
  rw [he,hq]
  grind

/-- If original future phases are a lifted AP, the exact shear
cancellation makes transformed LLH phases have half-odd sum.
v are scaled by N relative to W, since beta*raw-state is a product. -/
theorem phase_sum_after_shear {N w1 w2 w3 n h1 h2 h3 v1 v2 v3 : Int}
    (hap : w1+w3-2*w2=N*n)
    (hs : h1+h2+h3=0)
    (hv1 : v1=N*w1+h1) (hv3 : v3=N*w3+h3)
    (hv2 : 2*v2= -4*N*w2+N^2+2*h2) :
    2*(v1+v2+v3)=N^2*(2*n+1) := by grind

/-- Ordinary fresh negative q wrap implies raw three-state sum zero. -/
theorem fresh_raw_zero {N q1 q2 q3 z1 z2 z3 : Int}
    (hap : q1+q3-2*q2= -N)
    (h1 : 3*z1=6*q1-N) (h3 : 3*z3=6*q3-N)
    (h2 : 3*z2=8*N-12*q2) : z1+z2+z3=0 := by omega

theorem inherited_raw_zero {N q1 q2 q3 z1 z2 z3 : Int}
    (hs : 2*(q1+q2+q3)=N)
    (h1 : 3*z1=6*q1-N) (h2 : 3*z2=6*q2-N)
    (h3 : 3*z3=6*q3-N) : z1+z2+z3=0 := by omega

/-- Shared threshold: negative phase wrap cannot have a high endpoint,
and cannot have a low midpoint, when every row lies inside [M,M+.75N]. -/
theorem common_threshold_branches {N M q1 q2 q3 : Int}
    (_hN : 0<N) (h1 : M<q1) (_h2 : M<q2) (h3 : M<q3)
    (_c1 : 4*q1<4*M+3*N) (c2 : 4*q2<4*M+3*N) (_c3 : 4*q3<4*M+3*N)
    (hap : q1+q3-2*q2 = -N) :
    2*q1<2*M+N ∧ 2*q3<2*M+N ∧ 2*M+N<2*q2 := by omega

/-- The inherited half-sum is low in every row whenever the sum of
floors is nonnegative. -/
theorem inherited_all_low {N m1 m2 m3 q1 q2 q3 : Int}
    (hm : 0≤m1+m2+m3)
    (h1 : m1<q1) (h2 : m2<q2) (h3 : m3<q3)
    (hs : 2*(q1+q2+q3)=N) :
    2*q1<2*m1+N ∧ 2*q2<2*m2+N ∧ 2*q3<2*m3+N := by omega

#print axioms negative_u_branches
#print axioms clipped_signed_sum
#print axioms negative_u_opposite_sheets
#print axioms equal_u_same_endpoint_sheet
#print axioms raw_seam_sum
#print axioms seam_shear_zero
#print axioms raw_parent_sum
#print axioms full_shear_zero
#print axioms phase_sum_after_shear
#print axioms fresh_raw_zero
#print axioms inherited_raw_zero
#print axioms common_threshold_branches
#print axioms inherited_all_low

end FoldShear
