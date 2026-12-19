import FaultMain

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ}

/-- The number of neighbors inside a prescribed set. -/
def hits (G : Net V) (S : Finset V) (x : V) := (G.N x ∩ S).card

/-- Twice the internal edge count. -/
def inside (G : Net V) (S : Finset V) := ∑ x ∈ S, hits G S x

theorem hits_eq (G : Net V) (S : Finset V) (x : V) :
    hits G S x = ∑ z ∈ S, if z ∈ G.N x then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  unfold hits
  congr 1
  ext z
  simp [and_comm]

/-- The local form of the Moore adjacency polynomial on an indicator vector. -/
theorem Moore.hits_row (h : Moore G k) (S : Finset V) (x : V) :
    hits G S x + (∑ y ∈ G.N x, hits G S y) + (if x ∈ S then 1 else 0)
      = S.card + (if x ∈ S then k else 0) := by
  have common (z : V) :
      (∑ y ∈ G.N x, if z ∈ G.N y then 1 else 0 : ℕ) = (G.N x ∩ G.N z).card := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp only [mem_filter,mem_inter]
    exact and_congr_right fun _ => ⟨fun a => G.sym a,fun a => G.sym a⟩
  have step (z : V) :
      routes G x z + (if z = x then 1 else 0) = 1 + (if z = x then k else 0) := by
    by_cases a : z = x
    · subst z
      simp [routes,G.loop,h.deg,add_comm]
    · simp [h.unique x z (Ne.symm a),a]
  have t := sum_congr (s₁ := S) rfl (fun z _ => step z)
  simp only [sum_add_distrib] at t
  simp_rw [hits_eq]
  rw [sum_comm (s := G.N x)]
  simp_rw [common]
  rw [← sum_add_distrib]
  simpa [routes, sum_add_distrib] using t

variable [Fintype V]

def cutSize (G : Net V) (S : Finset V) := ∑ x ∈ univ \ S, hits G S x

theorem Moore.order_from_row [Nonempty V] (h : Moore G k) :
    Fintype.card V = k^2+1 := by
  let x := Classical.arbitrary V
  have t := h.hits_row univ x
  simp [hits,h.deg,pow_two] at t
  rw [pow_two]; omega

/-- Count pairs consisting of a point of S and a neighbor, with weights. -/
theorem hits_swap (G : Net V) (S : Finset V) (w : V → ℕ) :
    ∑ x, hits G S x * w x = ∑ z ∈ S, ∑ x ∈ G.N z, w x := by
  have m (x : V) : hits G S x * w x = ∑ z ∈ S, if x ∈ G.N z then w x else 0 := by
    have a (z : V) : x ∈ G.N z ↔ z ∈ G.N x := ⟨fun t => G.sym t,fun t => G.sym t⟩
    simp_rw [hits_eq, sum_mul, a, ite_mul, one_mul, zero_mul]
  simp_rw [m]
  rw [sum_comm]
  simp

theorem Moore.hits_first (h : Moore G k) (S : Finset V) :
    ∑ x, hits G S x = S.card * k := by
  simpa [h.deg] using hits_swap G S (fun _ => 1)

theorem Moore.cut_inside (h : Moore G k) (S : Finset V) :
    cutSize G S + inside G S = S.card*k := by
  rw [← h.hits_first, cutSize, inside]
  exact sum_sdiff (subset_univ _)

theorem Moore.hits_second (h : Moore G k) (S : Finset V) :
    (∑ x, (hits G S x)^2) + inside G S + S.card = S.card*(S.card+k) := by
  simp_rw [pow_two]
  rw [hits_swap, inside]
  have a := sum_congr (s₁ := S) rfl (fun x px => by simpa only [if_pos px] using h.hits_row S x)
  rw [sum_add_distrib,sum_add_distrib] at a
  simpa [add_comm,add_left_comm,add_assoc] using a

#print axioms Moore.hits_row
#print axioms Moore.order_from_row
#print axioms hits_swap
#print axioms Moore.hits_first
#print axioms Moore.cut_inside
#print axioms Moore.hits_second

/-- A scaled, translated neighbor count with an extra shift on S. -/
def residual (G : Net V) (S : Finset V) (a u v : ℤ) (x : V) :=
  u * ((hits G S x : ℤ) + (if x ∈ S then a else 0)) - v

theorem Moore.shifted_first (h : Moore G k) (S : Finset V) (a u v : ℤ) :
    ∑ x, residual G S a u v x =
      u * S.card * (k+a) - Fintype.card V * v := by
  have p : ∑ x, (hits G S x : ℤ) = S.card * (k:ℤ) := by exact_mod_cast h.hits_first S
  unfold residual
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,p]
  simp
  ring

theorem Moore.shifted_second (h : Moore G k) (S : Finset V) (a u v : ℤ) :
    ∑ x, (residual G S a u v x)^2 =
      u^2 * (S.card * ((S.card:ℤ)+k-1+a^2) + (2*a-1)*inside G S)
        - 2*u*v*S.card*(k+a) + Fintype.card V * v^2 := by
  have p : ∑ x, (hits G S x : ℤ) = S.card * (k:ℤ) := by exact_mod_cast h.hits_first S
  have q : (∑ x, (hits G S x : ℤ)^2) + inside G S + S.card =
      S.card * ((S.card:ℤ)+k) := by exact_mod_cast h.hits_second S
  have z : (∑ x ∈ S, (hits G S x:ℤ)) = (inside G S:ℤ) := by simp [inside]
  have step (x : V) : (residual G S a u v x)^2 =
      u^2*(hits G S x:ℤ)^2 + 2*a*u^2*(if x ∈ S then (hits G S x:ℤ) else 0)
      + (if x ∈ S then u^2*a^2-2*u*v*a else 0) - 2*u*v*hits G S x + v^2 := by
    unfold residual
    split <;> ring
  simp_rw [step]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_mem,univ_inter,
    sum_const,card_univ,nsmul_eq_mul,z,p]
  rw [show (∑ x, (hits G S x : ℤ)^2) =
    S.card * ((S.card:ℤ)+k) - inside G S - S.card by omega]
  ring

theorem Moore.cut57_squares [Nonempty V] (h : Moore G 57) (S : Finset V) :
    (∑ x, (residual G S 8 50 S.card x)^2) =
      750 * ((S.card:ℤ)*(3250-S.card) - 50 * cutSize G S) ∧
    (∑ x, (residual G S (-7) 65 S.card x)^2) =
      975 * (65 * (cutSize G S:ℤ) - (S.card:ℤ)*(3250-S.card)) := by
  have d : (cutSize G S:ℤ) + inside G S = S.card * (57:ℤ) := by exact_mod_cast h.cut_inside S
  have n : (Fintype.card V:ℤ) = 3250 := by rw [h.order_from_row]; norm_num
  rw [h.shifted_second,h.shifted_second,n,
    show (inside G S:ℤ) = S.card * (57:ℤ) - cutSize G S by omega]
  norm_num
  constructor <;> ring

omit [DecidableEq V] in
theorem sum_sq_zero_iff_all (f : V → ℤ) :
    (∑ x, (f x)^2) = 0 ↔ ∀ x, f x = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

theorem Moore.cut57 [Nonempty V] (h : Moore G 57) (S : Finset V) :
    let t := (S.card:ℤ)*(3250-S.card)
    let c := (cutSize G S:ℤ)
    50*c ≤ t ∧ t ≤ 65*c ∧
    (50*c=t ↔ ∀ x, residual G S 8 50 S.card x = 0) ∧
    (t=65*c ↔ ∀ x, residual G S (-7) 65 S.card x = 0) := by
  obtain ⟨a,b⟩ := h.cut57_squares S
  have p : (0:ℤ) ≤ ∑ x, (residual G S 8 50 S.card x)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have q : (0:ℤ) ≤ ∑ x, (residual G S (-7) 65 S.card x)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  dsimp only
  rw [← sum_sq_zero_iff_all, ← sum_sq_zero_iff_all]
  omega

#print axioms Moore.shifted_first
#print axioms Moore.shifted_second
#print axioms Moore.cut57_squares
#print axioms Moore.cut57

omit [DecidableEq V] in
/-- An integer whose nearest permitted values straddle zero has a minimum
second moment once its first moment is fixed. -/
theorem residue_moment (f : V → ℤ) (u r : ℤ) (sum0 : (∑ x, f x) = 0)
    (lattice : ∀ x, ∃ v : ℤ, f x + r = u * v) :
    Fintype.card V * r * (u-r) ≤ (∑ x, (f x)^2) ∧
    ((∑ x, (f x)^2) = Fintype.card V * r * (u-r) ↔
      ∀ x, f x = -r ∨ f x = u-r) := by
  let err (x : V) := (f x+r)*(f x+r-u)
  have pos (x : V) (_ : x ∈ univ) : 0 ≤ err x := by
    obtain ⟨v,b⟩ := lattice x
    have t : 0 ≤ v*(v-1) := by
      rcases le_or_gt v 0 with a|a
      · exact mul_nonneg_of_nonpos_of_nonpos a (by omega)
      · exact mul_nonneg (by omega) (by omega)
    unfold err
    rw [b,show u*v*(u*v-u)=u^2*(v*(v-1)) by ring]
    exact mul_nonneg (sq_nonneg _) t
  have link : ∑ x, err x = ∑ x, (f x)^2 - Fintype.card V * r * (u-r) := by
    have expand (x : V) : err x = (f x)^2 + (2*r-u)*f x - r*(u-r) := by
      unfold err; ring
    simp only [expand,sum_sub_distrib,sum_add_distrib,← mul_sum,sum0,sum_const,
      card_univ,nsmul_eq_mul]
    ring
  have a := sum_nonneg pos
  constructor
  · omega
  rw [← sub_eq_zero,← link,sum_eq_zero_iff_of_nonneg pos]
  simp only [mem_univ,forall_const,err,mul_eq_zero]
  exact forall_congr' fun _ => by omega

theorem Moore.rounded_cut57 [Nonempty V] (h : Moore G 57) (S : Finset V)
    (q r j t : ℤ) (lo : (S.card:ℤ) = 50*q + r) (hi : (S.card:ℤ) = 65*j + t) :
    let D := (S.card:ℤ)*(3250-S.card)
    let c := (cutSize G S:ℤ)
    13*r*(50-r) ≤ 3*(D-50*c) ∧ 10*t*(65-t) ≤ 3*(65*c-D) ∧
    (13*r*(50-r) = 3*(D-50*c) ↔
      ∀ x, residual G S 8 50 S.card x = -r ∨ residual G S 8 50 S.card x = 50-r) ∧
    (10*t*(65-t) = 3*(65*c-D) ↔
      ∀ x, residual G S (-7) 65 S.card x = -t ∨ residual G S (-7) 65 S.card x = 65-t) := by
  have n : (Fintype.card V:ℤ) = 3250 := by rw [h.order_from_row]; norm_num
  obtain ⟨a,b⟩ := h.cut57_squares S
  have A := residue_moment (residual G S 8 50 S.card) 50 r
    (by rw [h.shifted_first, n]; norm_num; ring)
    (by intro x; refine ⟨(hits G S x:ℤ)+(if x ∈ S then 8 else 0)-q,?_⟩; unfold residual; omega)
  have B := residue_moment (residual G S (-7) 65 S.card) 65 t
    (by rw [h.shifted_first, n]; norm_num; ring)
    (by intro x; refine ⟨(hits G S x:ℤ)+(if x ∈ S then -7 else 0)-j,?_⟩; unfold residual; omega)
  rw [n,a] at A
  rw [n,b] at B
  dsimp only
  rw [← A.2, ← B.2]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [A.1]
  · linarith only [B.1]
  · constructor <;> intro eq <;> linarith only [eq]
  · constructor <;> intro eq <;> linarith only [eq]

#print axioms residue_moment
#print axioms Moore.rounded_cut57
end Shortcuts.Horizon
