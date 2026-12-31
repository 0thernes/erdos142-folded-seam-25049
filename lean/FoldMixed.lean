module
public import Std

@[expose] public section


namespace FoldMixed

set_option maxHeartbeats 200000

-- All variables are signed integer ticks. S represents one full turn and
-- half represents one half-turn; arbitrary positive scale is allowed.
-- The hypotheses clear rational denominators rather than round constants.

theorem congruent_near (S a b : Int) (_hS : 0 < S)
    (hlo : -S < a - b) (hhi : a - b < S)
    (hc : a % S = b % S) : a = b := by
  by_cases h : 0 ≤ a - b
  · have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc
    rw [Int.emod_eq_of_lt h hhi] at hz
    omega
  · have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc.symm
    rw [Int.emod_eq_of_lt (show 0 ≤ b - a by omega)
      (show b - a < S by omega)] at hz
    omega

-- r∈(-.014,.022); L=65/144-(65/24)r and P*=253/360.
theorem seam_geometry (S r L P : Int) (hS : 0 < S)
    (hrlo : -7*S < 500*r) (hrhi : 500*r < 11*S)
    (hL : 144*L = 65*S - 390*r) (hP : 360*P = 253*S) :
    0 < L ∧ 2*L < S ∧ L < P ∧ P < S := by
  omega

-- Midpoint: low endpoint phases s1+s3=2r.
-- t_i∈(A+g*s_i,B+b*s_i), A=1/36,B=29/96,b=19/16,g=-1/6.
-- The two congruences are the actual next-angle phase equations.
theorem negative_midpoint_high (S half r L c u s1 s3 t1 t3 phi : Int)
    (_hS : 0 < S) (hh : 2*half = S)
    (hrlo : -7*S < 500*r) (hrhi : 500*r < 11*S)
    (hL : 144*L = 65*S - 390*r)
    (hc : 48*c = 43*S - 114*r)
    (hu : 0 < u) (huU : 2*u < S+L)
    (hs : s1+s3=2*r)
    (ht1lo : 7200*t1 > 200*S - 1200*s1)
    (ht1hi : 7200*t1 < 2175*S + 8550*s1)
    (ht3lo : 7200*t3 > 200*S - 1200*s3)
    (ht3hi : 7200*t3 < 2175*S + 8550*s3)
    (hangle : (t1+t3+phi)%S = half%S)
    (hfold : phi%S = (c-u)%S) : L < u ∧ t1+t3+c-u=half := by
  let v := c-half+t1+t3
  have hvlo : L < v := by dsimp [v]; omega
  have hvhi : v < S := by dsimp [v]; omega
  have hLpos : 0 < L := by omega
  have hLlt : 2*L < S := by omega
  have hrew : (t1+t3+(c-u))%S = half%S := by
    calc
      (t1+t3+(c-u))%S = ((t1+t3)%S+(c-u)%S)%S := Int.add_emod ..
      _ = ((t1+t3)%S+phi%S)%S := by rw [← hfold]
      _ = (t1+t3+phi)%S := (Int.add_emod ..).symm
      _ = half%S := hangle
  have hshift := (Int.emod_add_cancel_right (u-half)).mpr hrew
  have hvc : v%S=u%S := by
    have hv : t1+t3+(c-u)+(u-half) = v := by dsimp [v]; omega
    have hu' : half+(u-half)=u := by omega
    rw [hv, hu'] at hshift
    exact hshift
  have vpos : 0 ≤ v := by omega
  have upos : 0 ≤ u := by omega
  have uhi : u < S := by omega
  rw [Int.emod_eq_of_lt vpos hvhi, Int.emod_eq_of_lt upos uhi] at hvc
  refine ⟨hvc ▸ hvlo, ?_⟩
  clear hangle hfold hrew hshift
  dsimp [v] at hvc
  omega

-- Endpoint: s+r=2h. t_low∈(A+gs,B+bs);
-- t_high∈(j-2gh,H-2bh). D=half-t_low-t_high.
-- theta0 = B-2A-j + b*r + u/2, before reducing modulo one.
-- The two sheet alternatives use theta0 and theta0+half respectively.

theorem endpoint_raw_window (S half r s h tLow tHigh D : Int)
    (hh : 2*half = S) (hs : s+r=2*h)
    (htLlo : 7200*tLow > 200*S - 1200*s)
    (htLhi : 7200*tLow < 2175*S + 8550*s)
    (htHlo : 7200*tHigh > 684*S + 2400*h)
    (htHhi : 7200*tHigh < 1404*S - 17100*h)
    (hD : D=half-tLow-tHigh) :
    21*S+8550*r < 7200*D ∧ 7200*D < 2716*S-1200*r := by
  omega


private theorem domain_u (S r L u : Int) (hS : 0 < S)
    (hrlo : -7*S < 500*r) (hL : 144*L=65*S-390*r)
    (huU : 2*u<S+L) : 4*u<3*S := by omega

private theorem theta_pos (S r u theta0 : Int) (hS : 0<S)
    (hrlo : -7*S<500*r) (hu : 0<u)
    (hth : 7200*theta0=1091*S+8550*r+3600*u) :
    0<theta0 := by omega

private theorem theta_hi (S r u theta0 : Int) (hS : 0<S)
    (hrhi : 500*r<11*S) (hU : 4*u<3*S)
    (hth : 7200*theta0=1091*S+8550*r+3600*u) :
    4*theta0<3*S := by omega

private theorem D_min (S r D : Int) (hS : 0<S)
    (hrlo : -7*S<500*r) (hDlo : 21*S+8550*r<7200*D) :
    -S<4*D := by omega

private theorem D_max (S r D : Int) (hS : 0<S)
    (hrlo : -7*S<500*r) (hDhi : 7200*D<2716*S-1200*r) :
    2*D<S := by omega

private theorem zero_finish (S r L u theta0 D : Int)
    (hL : 144*L=65*S-390*r)
    (hth : 7200*theta0=1091*S+8550*r+3600*u)
    (hDhi : 7200*D<2716*S-1200*r) (heq : theta0=D) :
    u<L := by omega

private theorem one_finish (S half r P u theta0 D : Int)
    (hh : 2*half=S) (hP : 360*P=253*S)
    (hth : 7200*theta0=1091*S+8550*r+3600*u)
    (hDlo : 21*S+8550*r<7200*D) (heq : theta0-half=D) :
    P<u := by omega

private theorem zero_near (S theta0 D : Int)
    (_hS : 0<S) (hthetaPos : 0<theta0)
    (hthetaHi : 4*theta0<3*S) (hDmin : -S<4*D) (hDmax : 2*D<S) :
    -S<theta0-D ∧ theta0-D<S := by omega

private theorem one_near (S half theta0 D : Int)
    (hS : 0<S) (hh : 2*half=S) (hthetaPos : 0<theta0)
    (hthetaHi : 4*theta0<3*S) (hDmin : -S<4*D) (hDmax : 2*D<S) :
    -S<theta0-half-D ∧ theta0-half-D<S := by omega

theorem endpoint_sheet_zero_low (S r L u theta0 D : Int)
    (hS : 0 < S)
    (hrlo : -7*S < 500*r) (hrhi : 500*r < 11*S)
    (hL : 144*L = 65*S - 390*r)
    (hu : 0 < u) (huU : 2*u < S+L)
    (hth : 7200*theta0 = 1091*S+8550*r+3600*u)
    (hDlo : 21*S+8550*r < 7200*D)
    (hDhi : 7200*D < 2716*S-1200*r)
    (hphase : theta0%S=D%S) : u<L ∧ theta0=D := by
  have hU := domain_u S r L u hS hrlo hL huU
  have htpos := theta_pos S r u theta0 hS hrlo hu hth
  have hthi := theta_hi S r u theta0 hS hrhi hU hth
  have hdmin := D_min S r D hS hrlo hDlo
  have hdmax := D_max S r D hS hrlo hDhi
  have hn := zero_near S theta0 D hS htpos hthi hdmin hdmax
  have heq := congruent_near S theta0 D hS hn.1 hn.2 hphase
  exact ⟨zero_finish S r L u theta0 D hL hth hDhi heq, heq⟩

theorem endpoint_sheet_one_cut (S half r L P u theta0 D : Int)
    (hS : 0 < S) (hh : 2*half=S)
    (hrlo : -7*S < 500*r) (hrhi : 500*r < 11*S)
    (hL : 144*L = 65*S - 390*r) (hP : 360*P=253*S)
    (hu : 0 < u) (huU : 2*u < S+L)
    (hth : 7200*theta0 = 1091*S+8550*r+3600*u)
    (hDlo : 21*S+8550*r < 7200*D)
    (hDhi : 7200*D < 2716*S-1200*r)
    (hphase : (theta0+half)%S=D%S) : P<u := by
  have hw : (theta0-half)%S=(theta0+half)%S := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have he : theta0-half-(theta0+half) = -S := by omega
    rw [he]
    simp
  have hphase' := hw.trans hphase
  have hU := domain_u S r L u hS hrlo hL huU
  have htpos := theta_pos S r u theta0 hS hrlo hu hth
  have hthi := theta_hi S r u theta0 hS hrhi hU hth
  have hdmin := D_min S r D hS hrlo hDlo
  have hdmax := D_max S r D hS hrlo hDhi
  have hn := one_near S half theta0 D hS hh htpos hthi hdmin hdmax
  have heq := congruent_near S (theta0-half) D hS hn.1 hn.2 hphase'
  exact one_finish S half r P u theta0 D hh hP hth hDlo heq

-- If the e=1 sheet in the high part is deleted at/above P*, it
-- cannot occur in the mixed endpoint incidence. e=0 is forced below L.
theorem endpoint_retained_zero (S half r L P u theta0 D e : Int)
    (hS : 0 < S) (hh : 2*half=S)
    (hrlo : -7*S < 500*r) (hrhi : 500*r < 11*S)
    (hL : 144*L = 65*S - 390*r) (hP : 360*P=253*S)
    (hu : 0 < u) (huU : 2*u < S+L)
    (hth : 7200*theta0 = 1091*S+8550*r+3600*u)
    (hDlo : 21*S+8550*r < 7200*D)
    (hDhi : 7200*D < 2716*S-1200*r)
    (he : e=0 ∨ e=1)
    (hphase0 : e=0 → theta0%S=D%S)
    (hphase1 : e=1 → (theta0+half)%S=D%S)
    (hretain : e=1 → u≤P) : e=0 ∧ u<L ∧ theta0=D := by
  rcases he with h0 | h1
  · exact ⟨h0, endpoint_sheet_zero_low S r L u theta0 D hS hrlo hrhi hL hu huU hth hDlo hDhi (hphase0 h0)⟩
  · have hc := endpoint_sheet_one_cut S half r L P u theta0 D hS hh hrlo hrhi hL hP hu huU hth hDlo hDhi (hphase1 h1)
    have hle := hretain h1
    exact False.elim ((Int.not_lt.mpr hle) hc)


-- Raw signed sums are exactly zero before clipping. All relations use
-- tick coefficients cleared from ZL=2q-1/3 and ZH=8/3-4q.
theorem midpoint_raw_signed (S half t1 t3 c u z1 z3 yV Y : Int)
    (hh : 2*half=S) (hu : t1+t3+c-u=half)
    (hz1 : 3*z1=6*t1-S) (hz3 : 3*z3=6*t3-S)
    (hy : 3*yV=6*(c-u)-S) (hclip : Y≤yV) :
    z1+z3+yV=0 ∧ z1+z3+Y≤0 := by omega

theorem endpoint_raw_signed (S half r u tLow tHigh theta0 D zLow zHigh xD X0 : Int)
    (hh : 2*half=S) (hD : D=half-tLow-tHigh) (heq : theta0=D)
    (hth : 7200*theta0=1091*S+8550*r+3600*u)
    (hx : 3600*xD=-109*S+8550*r+3600*u)
    (hzL : 3*zLow=6*tLow-S) (hzH : 3*zHigh=6*tHigh-S)
    (hclip : X0≤xD) :
    zLow+zHigh+xD=0 ∧ zLow+zHigh+X0≤0 := by
  have hraw : 3*xD=6*theta0-S := by omega
  omega

theorem midpoint_parent_raw_signed (S r s1 s3 z1 z3 zSeam : Int)
    (hs : s1+s3=2*r)
    (hz1 : 3*z1=6*s1-S) (hz3 : 3*z3=6*s3-S)
    (hzSeam : 3*zSeam=2*S-12*r) :
    z1+z3+zSeam=0 := by omega

theorem endpoint_parent_raw_signed (S r s h zLow zSeam zHigh : Int)
    (hs : s+r=2*h)
    (hzL : 3*zLow=6*s-S)
    (hzSeam : 3*zSeam=2*S+6*r)
    (hzHigh : 3*zHigh= -S-12*h) :
    zLow+zSeam+zHigh=0 := by omega

#print axioms congruent_near
#print axioms seam_geometry
#print axioms negative_midpoint_high
#print axioms endpoint_raw_window
#print axioms endpoint_sheet_zero_low
#print axioms endpoint_sheet_one_cut
#print axioms endpoint_retained_zero
#print axioms midpoint_raw_signed
#print axioms endpoint_raw_signed
#print axioms midpoint_parent_raw_signed
#print axioms endpoint_parent_raw_signed

end FoldMixed
