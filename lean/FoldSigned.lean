module
public import Std

@[expose] public section

namespace FoldSigned

-- Tick scale T is positive. All variables are signed integer ticks;
-- multiplied inequalities avoid divisions and rounding.
theorem signedFloorCap (T x1 x2 x3 m1 m2 m3 c1 c2 c3 : Int)
    (hx : x1+x2+x3 ≤ 0)
    (hm1 : -x1 ≤ 12*m1) (hm2 : -x2 ≤ 12*m2) (hm3 : -x3 ≤ 12*m3)
    (hc1 : 32*c1 ≤ 16*T+19*x1)
    (hc2 : 32*c2 ≤ 16*T+19*x2)
    (hc3 : 32*c3 ≤ 16*T+19*x3) :
    0 ≤ m1+m2+m3 ∧ 2*(c1+c2+c3) ≤ 3*T := by
  omega

theorem signedCommonThreshold (T x1 x2 x3 M c1 c2 c3 : Int)
    (hx : x1+x2+x3 ≤ 0)
    (hm1 : -x1 ≤ 12*M) (hm2 : -x2 ≤ 12*M) (hm3 : -x3 ≤ 12*M)
    (hc1 : 32*c1 ≤ 16*T+19*x1)
    (hc2 : 32*c2 ≤ 16*T+19*x2)
    (hc3 : 32*c3 ≤ 16*T+19*x3) :
    0 ≤ 3*M ∧ 2*(c1+c2+c3) ≤ 3*T := by
  simpa [show M+M+M=3*M by omega] using
    signedFloorCap T x1 x2 x3 M M M c1 c2 c3 hx hm1 hm2 hm3 hc1 hc2 hc3

theorem halfSumUnique (T q1 q2 q3 m1 m2 m3 c1 c2 c3 : Int)
    (_hT : 0<T)
    (hm : 0≤m1+m2+m3) (hc : 2*(c1+c2+c3)≤3*T)
    (hl1 : m1<q1) (hl2 : m2<q2) (hl3 : m3<q3)
    (hu1 : q1<c1) (hu2 : q2<c2) (hu3 : q3<c3)
    (hmod : (2*(q1+q2+q3)-T) % (2*T) = 0) :
    2*(q1+q2+q3)=T := by
  have hlo : -(2*T)<2*(q1+q2+q3)-T := by omega
  have hhi : 2*(q1+q2+q3)-T<2*T := by omega
  -- Split at the desired half sum and use remainder of a short interval.
  by_cases hneg : 2*(q1+q2+q3)-T<0
  · have hv : 0≤2*(q1+q2+q3)-T+2*T := by omega
    have hw : 2*(q1+q2+q3)-T+2*T<2*T := by omega
    have hrem : (2*(q1+q2+q3)-T+2*T) % (2*T)=0 := by
      rw [Int.add_emod, hmod, Int.emod_self, Int.zero_add, Int.zero_emod]
    rw [Int.emod_eq_of_lt hv hw] at hrem
    omega
  · rw [Int.emod_eq_of_lt (by omega) hhi] at hmod
    omega

theorem forcedAllLow (T q1 q2 q3 m1 m2 m3 : Int)
    (hm : 0≤m1+m2+m3) (hs : 2*(q1+q2+q3)=T)
    (h1 : m1<q1) (h2 : m2<q2) (h3 : m3<q3) :
    2*q1<2*m1+T ∧ 2*q2<2*m2+T ∧ 2*q3<2*m3+T := by omega

-- 3*z_i = 6*q_i - T encodes exact low map z=2q-1/3.
theorem lowPropagation (T q1 q2 q3 z1 z2 z3 : Int)
    (hs : 2*(q1+q2+q3)=T)
    (hz1 : 3*z1=6*q1-T) (hz2 : 3*z2=6*q2-T)
    (hz3 : 3*z3=6*q3-T) : z1+z2+z3=0 := by omega

-- The ordinary chart's second floor term ensures cap width <= 3/4.
-- Split at bx/2-1/4 = 0; the max/min formulas imply these hypotheses.
theorem ordinaryWidth (T x m c : Int)
    (hm : min (19*x-8*T) 0 ≤ 32*m)
    (hc1 : 32*c≤16*T+19*x) (hc2 : 4*c≤3*T) :
    4*c≤3*T+4*m := by
  by_cases h : 19*x-8*T≤0
  · rw [Int.min_eq_left h] at hm
    omega
  · rw [Int.min_eq_right (by omega)] at hm
    omega

-- Either optional cap is legitimate for the sum. This does not prove
-- the altered operator agrees with the unaltered one or is monotone.
theorem clippedCapWidth (T M C : Int)
    (hC : 4*C≤3*T+4*M) : 4*(C-M)≤3*T := by omega

-- Common ordinary state, strict rows and enough high-cap restriction.
theorem freshNegativeSplit (T m c q1 q2 q3 z1 z2 z3 : Int)
    (_hT : 0<T) (hcap : 4*c≤3*T+4*m)
    (hl1 : m<q1) (_hl2 : m<q2) (hl3 : m<q3)
    (hu2 : q2<c) (hcarry : q1+q3=2*q2-T)
    (hz1 : 3*z1=6*q1-T) (hz2 : 3*z2=8*T-12*q2)
    (hz3 : 3*z3=6*q3-T) :
    2*q1<2*m+T ∧ 2*m+T<2*q2 ∧ 2*q3<2*m+T ∧ z1+z2+z3=0 := by omega

-- Terminal three signed states in (0,1/6) cannot have a half-sum modulo 1.
theorem terminalInterval (T q1 q2 q3 : Int)
    (_hT : 0<T) (h1 : 0<q1 ∧ 6*q1<T)
    (h2 : 0<q2 ∧ 6*q2<T) (h3 : 0<q3 ∧ 6*q3<T) :
    (2*(q1+q2+q3)-T) % (2*T) ≠ 0 := by
  intro h
  have ha : 0≤2*(q1+q2+q3)-T+2*T := by omega
  have hb : 2*(q1+q2+q3)-T+2*T<2*T := by omega
  have hrem : (2*(q1+q2+q3)-T+2*T) % (2*T)=0 := by
    rw [Int.add_emod, h, Int.emod_self, Int.zero_add, Int.zero_emod]
  rw [Int.emod_eq_of_lt ha hb] at hrem
  omega

-- Marked parent d1=7/500, d2=1/250. Scaled r,s,h are offsets.
-- Strict direct lower bound and seam midpoint incidence imply a short s interval.
theorem activatedSeamMidpoint (T r s1 s2 : Int)
    (_hT : 0<T) (hr : 500*r<11*T)
    (hs1 : -7*T<500*s1) (hs2 : -7*T<500*s2)
    (hcarry : s1+s2=2*r) :
    500*s1<29*T ∧ 500*s2<29*T ∧ 6*s1<T ∧ 6*s2<T := by omega

theorem activatedSeamEndpoint (T r s h : Int)
    (_hT : 0<T) (hr : -7*T<500*r)
    (hh : 500*h<2*T) (hs : -7*T<500*s)
    (hcarry : s+r=2*h) :
    500*s<11*T ∧ 6*s<T := by omega

-- A=1/36, B=29/96, g=-1/6, b=19/16.
-- t>A+g*s and t<B+b*s for the entire activated s range.
theorem activatedNextOrdinaryPhase (T s t : Int)
    (_hT : 0<T) (hs1 : -7*T<500*s) (hs2 : 500*s<29*T)
    (ht1 : T-6*s<36*t) (ht2 : 96*t<29*T+114*s) :
    0<t ∧ 2*t<T := by omega

theorem terminalNarrowInterval (T q1 q2 q3 : Int)
    (_hT : 0<T)
    (h1 : 2*T<25*q1 ∧ 25*q1<3*T)
    (h2 : 2*T<25*q2 ∧ 25*q2<3*T)
    (h3 : 2*T<25*q3 ∧ 25*q3<3*T) :
    (2*(q1+q2+q3)-T) % (2*T) ≠ 0 := by
  exact terminalInterval T q1 q2 q3 _hT
    (by omega) (by omega) (by omega)

end FoldSigned
#print axioms FoldSigned.signedFloorCap
#print axioms FoldSigned.signedCommonThreshold
#print axioms FoldSigned.halfSumUnique
#print axioms FoldSigned.forcedAllLow
#print axioms FoldSigned.lowPropagation
#print axioms FoldSigned.freshNegativeSplit
#print axioms FoldSigned.terminalInterval

#print axioms FoldSigned.activatedSeamMidpoint
#print axioms FoldSigned.activatedSeamEndpoint
#print axioms FoldSigned.activatedNextOrdinaryPhase
#print axioms FoldSigned.terminalNarrowInterval

#print axioms FoldSigned.ordinaryWidth
#print axioms FoldSigned.clippedCapWidth
