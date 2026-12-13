import AppendixSpec
set_option autoImplicit false
namespace Shortcuts.BinaryProbability

/-- The first k binary digits of p give the lower endpoint digitsValue / 2^k. -/
def digitsValue (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => 2*digitsValue bits k + (if bits k then 1 else 0)
def off (bits : Nat → Bool) (k : Nat) := 2^k-digitsValue bits k
private theorem small (bits : Nat → Bool) (k : Nat) : digitsValue bits k<2^k := by
  induction k with
  | zero => simp [digitsValue]
  | succ k ih => rw [digitsValue,Nat.pow_succ];cases bits k <;> simp_all <;> omega
private theorem denom (bits : Nat → Bool) (k : Nat) : off bits k+digitsValue bits k=2^k := by
  have := small bits k;unfold off;omega
private theorem extend (bits : Nat → Bool) (j t : Nat) :
    2^t*digitsValue bits j≤digitsValue bits (j+t) ∧ off bits (j+t)≤2^t*off bits j := by
  have low : 2^t*digitsValue bits j≤digitsValue bits (j+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ,Nat.mul_right_comm,Nat.add_succ,digitsValue]
      split <;> omega
  have a:=congrArg (2^t*·) (denom bits j)
  dsimp only at a
  rw [Nat.mul_add,Nat.mul_comm (2^t) (2^j),←Nat.pow_add] at a
  have b:=denom bits (j+t)
  exact ⟨low,by omega⟩

def sampled (bits : Nat → Bool) (k : Nat) (a : Profile) :=
  score a (digitsValue bits k) (off bits k)

/-- Non-strict order of the limiting expected scores: every positive reciprocal
tolerance eventually bounds the difference of the normalized samples. -/
def LimitLE (bits : Nat → Bool) (a b : Profile) :=
  ∀ t : Nat, ∃ j : Nat, ∀ k : Nat, j≤k →
    t*sampled bits k a≤t*sampled bits k b+2^k
/-- Strict order with one fixed positive separation 1/t at every later sample. -/
def LimitLT (bits : Nat → Bool) (a b : Profile) :=
  ∃ t : Nat, 0<t ∧ ∃ j : Nat, ∀ k : Nat, j≤k →
    t*sampled bits k a+2^k≤t*sampled bits k b
def BelowOrAt (bits : Nat → Bool) (L H : Nat) :=
  ∀ k, digitsValue bits k*(L+H)≤2^k*L
def At (bits : Nat → Bool) (L H : Nat) :=
  BelowOrAt bits L H ∧ ∀ k, 2^k*L≤(digitsValue bits k+1)*(L+H)
def Above (bits : Nat → Bool) (L H : Nat) :=
  ∃ j, 2^j*L<digitsValue bits j*(L+H)

private theorem bounds {bits : Nat → Bool} (k L H : Nat) :
    (digitsValue bits k*(L+H)≤2^k*L ↔ digitsValue bits k*H≤off bits k*L) ∧
    (2^k*L≤(digitsValue bits k+1)*(L+H) ↔ off bits k*L≤digitsValue bits k*H+(L+H)) := by
  rw [←denom bits k,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  omega

theorem before {n L H : Nat} {a b : Profile} (c : FirstCertificate n a b L H)
    (bits : Nat → Bool) (early : BelowOrAt bits L H) (e f : Chord n) (leg : valid e f=true) :
    LimitLE bits (profile e f) a := by
  intro t;refine ⟨0,?_⟩;intro k _
  have h:=c.before e f leg _ _ ((bounds k L H).1.mp (early k))
  exact Nat.le_trans (Nat.mul_le_mul_left t h) (Nat.le_add_right _ _)

theorem tie {n L H : Nat} {a b : Profile} (c : FirstCertificate n a b L H)
    (bits : Nat → Bool) (atPoint : At bits L H) : LimitLE bits b a ∧ LimitLE bits a b := by
  obtain ⟨g,h,leg,eq⟩:=c.attainB
  constructor
  · rw [←eq];exact before c bits atPoint.1 g h leg
  · intro t;refine ⟨t*(L+H),?_⟩;intro k hk
    have bh:=(bounds k L H).2.mp (atPoint.2 k)
    have smallGap : sampled bits k a≤sampled bits k b+(L+H) := by
      unfold sampled score;rw [c.soloDiff,c.jointDiff,Nat.mul_add,Nat.mul_add];omega
    have z:=Nat.mul_le_mul_left t smallGap
    rw [Nat.mul_add] at z
    have powBound : k<2^k := Nat.lt_two_pow_self
    omega

theorem after {n L H : Nat} {a b : Profile} (c : FirstCertificate n a b L H)
    (bits : Nat → Bool) (later : Above bits L H) : LimitLT bits a b := by
  obtain ⟨j,hj⟩:=later
  have gap : off bits j*L+1≤digitsValue bits j*H := by
    have hc:=(bounds (bits:=bits) j L H).1
    omega
  refine ⟨2^j,Nat.pow_pos (by decide),j,?_⟩
  intro k hk
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hk
  have ex:=extend bits j t
  have lo:=Nat.mul_le_mul_right H ex.1
  have hi:=Nat.mul_le_mul_right L ex.2
  have z:=Nat.mul_le_mul_left (2^t) gap
  rw [Nat.mul_add,Nat.mul_one] at z
  rw [Nat.mul_assoc] at hi lo
  have margin : off bits (j+t)*L+2^t≤digitsValue bits (j+t)*H := by omega
  have scores : sampled bits (j+t) a+2^t≤sampled bits (j+t) b := by
    unfold sampled score;rw [c.soloDiff,c.jointDiff,Nat.mul_add,Nat.mul_add];omega
  have ans:=Nat.mul_le_mul_left (2^j) scores
  rw [Nat.mul_add,←Nat.pow_add] at ans
  exact ans
theorem constant_row {n S T : Nat} {e f : Chord n} (c : Cert.ConstantRow n e f S T)
    (bits : Nat → Bool) (g h : Chord n) (leg : valid g h=true) :
    LimitLE bits (profile g h) (profile e f) := by
  intro t;refine ⟨0,?_⟩;intro k _
  have b:=c.dominates g h leg (digitsValue bits k) (off bits k)
  exact Nat.le_trans (Nat.mul_le_mul_left t b) (Nat.le_add_right _ _)

#print axioms constant_row
#print axioms before
#print axioms tie
#print axioms after
end Shortcuts.BinaryProbability
