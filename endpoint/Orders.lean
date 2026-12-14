import Continuum
import SlowThreshold
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Topology
noncomputable section
namespace Shortcuts.Spectrum

/-- The two-sided order holds at arbitrarily large sizes, with fixed bounds. -/
def Occurs (α : ℝ) : Prop :=
  ∃ A B : ℝ, 0<A ∧ ∀ N : ℕ, ∃ n : ℕ, N≤n ∧ ∃ p : ℝ,
    Threshold n p ∧ A≤(n:ℝ)^α*p ∧ (n:ℝ)^α*p≤B

theorem cert_initial {n L H : ℕ} {a b : Profile}
    (c : FirstCertificate n a b L H) : Initial n a := by
  refine ⟨c.attainA,?_,?_⟩
  · rintro _ ⟨e,f,v,rfl⟩
    exact (c.envelope e f v).1
  · rintro _ ⟨e,f,v,rfl⟩ eq
    have ht := (c.envelope e f v).2
    unfold score at ht
    rw [eq] at ht
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left ht) c.positive.1

theorem lower_est {n L H K : ℕ} (hn : 1≤n) (hl : 0<L) (bound : H≤K*n*L) :
    (1:ℝ)/((K:ℝ)+1) ≤ (n:ℝ)*((L:ℝ)/((L:ℝ)+H)) := by
  have h : (H:ℝ) ≤ (K:ℝ)*n*L := by exact_mod_cast bound
  have q : (L:ℝ) ≤ (n:ℝ)*L := by exact_mod_cast Nat.le_mul_of_pos_left L hn
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem upper_est {n L H K : ℕ} (hl : 0<L) (bound : n*L≤K*H) :
    (n:ℝ)*((L:ℝ)/((L:ℝ)+H)) ≤ (K:ℝ) := by
  have h : (n:ℝ)*L ≤ (K:ℝ)*H := by exact_mod_cast bound
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [show (0:ℝ)≤(K:ℝ)*L by positivity]

theorem uniform {n : ℕ} {p : ℝ} (hn : sizeCut≤n) (h : Threshold n p) :
    (1:ℝ)/36001 ≤ (n:ℝ)^2*p ∧ (n:ℝ)*p ≤ (upperConstant:ℝ) := by
  obtain ⟨a,b,L,H,c,rfl⟩ := h
  obtain ⟨x,y⟩ := rate_bounds (cert_initial c) hn c
  have ge := Nat.le_trans (by decide : 1 ≤ sizeCut) hn
  have u := lower_est (Nat.mul_le_mul ge ge) c.positive.1 x
  constructor
  · norm_num [sq] at u ⊢
    exact u
  · exact upper_est c.positive.1 y

theorem grows (s : ℤ × ℤ) (hs : s=(7,5) ∨ s=(21,15)) (i : ℕ) :
    let z := Pell.orbit s i
    i≤2*((Pell.leftTail z).toNat+(Pell.halfSpan z).toNat+1) := by
  have hd : 0<s.1 ∧ 0<s.2 ∧ 4*s.2≤3*s.1 ∧ s.1≤2*s.2 := by
    rcases hs with rfl|rfl <;> decide
  have u := Pell.cone hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 i
  dsimp only [Pell.leftTail,Pell.halfSpan] at *
  omega

theorem at_one : Occurs 1 := by
  refine ⟨1/(((6000:ℕ):ℝ)+1),upperConstant,by positivity,?_⟩
  intro N
  let i := max sizeCut N
  obtain ⟨b,L,H,c,h,g⟩ := slow_orbit_first i (le_max_left _ _)
  have hn := grows _ (Or.inl rfl) i
  have hi : 1≤ i := le_trans (by decide : 1≤sizeCut) (le_max_left _ _)
  refine ⟨_,le_trans (le_max_right _ N) hn,_,⟨_,b,L,H,c,rfl⟩,?_⟩
  rw [Real.rpow_one]
  exact ⟨lower_est (le_trans hi hn) c.positive.1 h,upper_est c.positive.1 g⟩

theorem at_two : Occurs 2 := by
  refine ⟨1/2,256,by norm_num,?_⟩
  intro N
  let i := max 200000 N
  have hi : 200000≤ i := le_max_left _ _
  have c := fast_orbit_first i hi
  have hn := grows _ (Or.inr rfl) i
  have bd := fast_scale i hi
  let z := Pell.orbit (21,15) i
  let l := (Pell.leftTail z).toNat
  let m := (Pell.halfSpan z).toNat
  let n := 2*(l+m+1)
  let J := (l+1)*(m-l-1)
  have u : (1:ℝ)+J≤2*((n:ℝ)*n) := by exact_mod_cast bd.1
  have v : (n:ℝ)*n≤256*(1+(J:ℝ)) := by exact_mod_cast bd.2
  refine ⟨n,le_trans (le_max_right _ N) hn,_,⟨_,_,1,J,c,rfl⟩,?_⟩
  rw [Real.rpow_two,sq,Nat.cast_one,←mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (by norm_num) (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem interior {α : ℝ} (h : 1<α) (g : α<2) : Occurs α := by
  obtain ⟨n,p,hn,hp,ht⟩ := prescribed_limit α 1 h g (by norm_num)
  refine ⟨1/2,2,by norm_num,?_⟩
  intro N
  obtain ⟨i,hi,lo,up⟩ := ((hn.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    ((ht.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).and
    (ht.eventually_lt_const (by norm_num : (1:ℝ)<2)))).exists
  exact ⟨n i,hi,p i,hp i,lo.le,up.le⟩

end Shortcuts.Spectrum
