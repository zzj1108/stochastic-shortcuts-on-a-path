import Separation
import BinaryProbability
set_option autoImplicit false
namespace Shortcuts

private theorem feasible_initial {n L H : Nat} {a b s : Profile} (c : FirstCertificate n a b L H)
    (feas : ∃ e f : Chord n, valid e f=true ∧ profile e f=s) :
    s.solo≤a.solo ∧ (s.solo=a.solo → s.joint≤a.joint) := by
  obtain ⟨e,f,leg,rfl⟩:=feas
  have ⟨hs,ht⟩:=c.envelope e f leg
  refine ⟨hs,?_⟩
  intro eq; unfold score at ht;rw [eq] at ht
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left ht) c.positive.1

theorem FirstCertificate.unique_initial {n L H U V : Nat} {a b g h : Profile}
    (c : FirstCertificate n a b L H) (d : FirstCertificate n g h U V) : a=g := by
  obtain ⟨s₁,t₁⟩:=feasible_initial c d.attainA
  obtain ⟨s₂,t₂⟩:=feasible_initial d c.attainA
  have eq:=Nat.le_antisymm s₂ s₁
  have eq2:=Nat.le_antisymm (t₂ eq) (t₁ eq.symm)
  cases a;cases g;congr

theorem FirstCertificate.unique_ratio {n L H U V : Nat} {a b g h : Profile}
    (c : FirstCertificate n a b L H) (d : FirstCertificate n g h U V) : L*V=U*H := by
  have eq:=c.unique_initial d;subst g
  have no (i j k m : Nat) (a b h : Profile) (c : FirstCertificate n a b i j)
      (d : FirstCertificate n a h k m) : ¬m*i<k*j := by
    intro late
    obtain ⟨e,f,leg,p⟩:=c.attainB
    have en:=(d.envelope e f leg).2
    rw [p] at en
    exact (Nat.not_lt_of_ge en) (c.after k m late)
  have x:=no L H U V a b h c d
  have y:=no U V L H a h b d c
  rw [Nat.mul_comm V L] at x
  rw [Nat.mul_comm H U] at y
  omega

/-- For the cut m/d < α and n ≥ 2 these are the upper/lower power comparisons
forced by K⁻¹ n⁻ᵅ ≤ L/(L+H) ≤ K n⁻ᵅ. Integer powers cover negative m as well. -/
def PowerBand (below : Int → Nat → Prop) (K N : Nat) : Prop :=
  ∀ n a b L H, max 2 N≤n → FirstCertificate n a b L H →
  ∀ (m : Int) (d : Nat), 0<d →
    (below m d → n^m.toNat*L^d≤K^d*(n^(-m).toNat*(L+H)^d)) ∧
    (¬below m d → n^(-m).toNat*(L+H)^d≤K^d*(n^m.toNat*L^d))

/-- Even allowing *any* predicate for the exponent cut, there is no power band.
Splitting the cut at 3/2 selects one of the two certified infinite sequences. -/
theorem no_uniform_power (below : Int → Nat → Prop) (K N : Nat) : ¬PowerBand below K N := by
  intro band
  by_cases side : below 3 2
  · obtain ⟨n,a,b,L,H,large,c,sep⟩:=(separated_scales K (max 2 N)).2
    have u:=((band n a b L H large c 3 2 (by decide)).1 side)
    change n^3*L^2≤K^2*(n^0*(L+H)^2) at u
    exact (Nat.not_le_of_lt sep) (by simpa [Nat.pow_succ,Nat.mul_assoc] using u)
  · obtain ⟨n,a,b,L,H,large,c,sep⟩:=(separated_scales K (max 2 N)).1
    have u:=((band n a b L H large c 3 2 (by decide)).2 side)
    change n^0*(L+H)^2≤K^2*(n^3*L^2) at u
    exact (Nat.not_le_of_lt sep) (by simpa [Nat.pow_succ,Nat.mul_assoc] using u)
/-- Signed integer part and binary digits for the fractional part of a real exponent. -/
def exponentCut (whole : Int) (bits : Nat → Bool) (m : Int) (d : Nat) : Prop :=
  ∃ k : Nat, m*2^k<(d : Int)*(whole*2^k+(BinaryProbability.digitsValue bits k : Int))

theorem no_binary_exponent (whole : Int) (bits : Nat → Bool) (K N : Nat) :
    ¬PowerBand (exponentCut whole bits) K N :=
  no_uniform_power _ _ _

#print axioms no_binary_exponent
#print axioms FirstCertificate.unique_initial
#print axioms FirstCertificate.unique_ratio
#print axioms no_uniform_power
end Shortcuts
