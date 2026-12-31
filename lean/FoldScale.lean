module
public import FoldAll

@[expose] public section

/-! Exact scale comparison for the fixed odd-grid construction.
No millionth power is evaluated by the kernel. The final endpoint assumes
accepted-parent density and the finite paid-bin selection bound. -/
namespace FoldScale
def s : Nat := 1000000
def B : Nat := 10^14+1
def Q (t : Nat) : Nat := 2^(20*s*t)+1

theorem B_odd : B%2=1 := by decide +kernel

/-- Elementary Bernoulli in natural arithmetic, valid even at a=0. -/
theorem bernoulli (a n : Nat) :
    a^(n+1)+n*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (a^(n+1)+n*a^n)*(a+1) := by
        have he : (a^(n+1)+n*a^n)*(a+1) =
            (a^(n+1+1)+(n+1)*a^(n+1))+n*a^n := by
          simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          ac_rfl
        rw [he]
        exact Nat.le_add_right _ _
      _ ≤ (a*(a+1)^n)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem doublingChunk (a : Nat) (ha : 0<a) :
    2*a^a ≤ (a+1)^a := by
  have h := bernoulli a a
  apply Nat.le_of_mul_le_mul_right (c:=a) _ ha
  calc
    _ = a^(a+1)+a*a^a := by rw [Nat.pow_succ, Nat.mul_comm a (a^a), ← Nat.two_mul, Nat.mul_assoc]
    _ ≤ a*(a+1)^a := h
    _ = _ := by ac_rfl

theorem symbolicMargin (a s : Nat) (ha : 0<a) (hs : a*14≤s) : 10000*a^s ≤ (a+1)^s := by
  have hc : 2*a^a ≤ (a+1)^a := doublingChunk a ha
  have hp := Nat.pow_le_pow_left hc 14
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
  have hf : (10000:Nat)≤2^14 := by decide +kernel
  have hbase : (a:Nat)≤(a+1) := by omega
  have htail := Nat.pow_le_pow_left hbase (s-a*14)
  have hsplit : a*14+(s-a*14)=s := by omega
  calc
    _ = (10000*a^(a*14))*a^(s-a*14) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, hsplit]
    _ ≤ (2^14*a^(a*14))*a^(s-a*14) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
    _ ≤ (a+1)^(a*14)*(a+1)^(s-a*14) := Nat.mul_le_mul hp htail
    _ = _ := by rw [← Nat.pow_add, hsplit]

theorem millionMargin : 10000*58063^s ≤ 58064^s := by
  have ok := symbolicMargin 58063 s (by decide) (by decide)
  rw [show (58063:Nat)+1 = 58064 by rfl] at ok
  exact ok

theorem Q_odd (t : Nat) (ht : 0<t) : Q t%2=1 := by
  have he : 0<20*s*t := Nat.mul_pos (by decide) ht
  have h : (2:Nat)^(20*s*t)%2=0 := by
    rw [Nat.pow_mod, show 2%2=0 by rfl, Nat.zero_pow he]
  unfold Q
  omega

theorem Q_square (t : Nat) : Q t^2 ≤ 4*2^(40*s*t) := by
  have hp : 1≤(2:Nat)^(20*s*t) := Nat.pow_pos (by decide)
  have h : Q t≤2*2^(20*s*t) := by unfold Q; omega
  calc
    _ ≤ (2*2^(20*s*t))^2 := Nat.pow_le_pow_left h 2
    _ = _ := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [show 20*s*t*2=40*s*t by calc
        _ = (20*2)*s*t := by ac_rfl
        _ = _ := rfl]

theorem capacity (t : Nat) : 2^(1020*s^2*t^2) ≤ Q t^(s*51*t) := by
  have h : (2:Nat)^(20*s*t) ≤ Q t := by unfold Q; omega
  have hp := Nat.pow_le_pow_left h (s*51*t)
  rw [← Nat.pow_mul] at hp
  rw [show 20*s*t*(s*51*t)=1020*s^2*t^2 by
    rw [Nat.pow_two, Nat.pow_two]
    calc
      _ = (20*51)*(s*s)*(t*t) := by ac_rfl
      _ = _ := rfl] at hp
  exact hp

theorem endpoint {N M z B' t : Nat}
    (hcount : N*58063^(s*(51*t))≤M*100000^(s*(51*t)))
    (hselection : M≤B'*(51*t)*Q t^2*z) :
    N≤204*B'*t*2^(80*s*t)*z := by
  apply Nat.le_of_mul_le_mul_right (c:=58063^(s*(51*t))) _ (Nat.pow_pos (by decide))
  calc
    _ ≤ M*100000^(s*(51*t)) := hcount
    _ ≤ (B'*(51*t)*Q t^2*z)*(58063^(s*(51*t))*2^(40*s*t)) :=
      Nat.mul_le_mul hselection (FoldAll.rateAmplify s t)
    _ ≤ (B'*(51*t)*(4*2^(40*s*t))*z)*(58063^(s*(51*t))*2^(40*s*t)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Q_square t)))
    _ = _ := by
      calc
        _ = (4*51)*B'*t*(2^(40*s*t)*2^(40*s*t))*z*58063^(s*(51*t)) := by ac_rfl
        _ = _ := by rw [← Nat.pow_add, ← Nat.add_mul, ← Nat.add_mul]

#print axioms B_odd
#print axioms bernoulli
#print axioms doublingChunk
#print axioms symbolicMargin
#print axioms millionMargin
#print axioms Q_odd
#print axioms Q_square
#print axioms capacity
#print axioms endpoint
end FoldScale
