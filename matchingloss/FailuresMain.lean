import ErasureMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z a b : V}
variable [Fintype V] {H : Net V}
def spreadOut (H : Net V) (k : ℕ) := ∀ x, deficit H k x≤1
def extreme (H : Net V) (k : ℕ) := ∀ x, deficit H k x=0 ∨ deficit H k x=k

omit [DecidableEq V] in
theorem moments (H : Net V) (k : ℕ) :
    mass H k≤energy H k ∧ energy H k≤k*mass H k ∧
    (energy H k=mass H k ↔ spreadOut H k) ∧
    (energy H k=k*mass H k ↔ extreme H k):=by
  have a (x : V) (_ : x∈univ) : deficit H k x≤(deficit H k x)^2:=by
    rcases Nat.eq_zero_or_pos (deficit H k x) with h|h
    · simp [h]
    · nlinarith
  have b (x : V) (_ : x∈univ) : (deficit H k x)^2≤k*deficit H k x:=by
    rw [pow_two];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold mass energy
  rw [mul_sum]
  refine ⟨sum_le_sum a,sum_le_sum b,?_,?_⟩
  · rw [eq_comm,sum_eq_sum_iff_of_le a]
    constructor
    · intro t x
      have z:=t x (mem_univ x)
      nlinarith
    · intro t x _
      have z:=t x
      have e : deficit H k x=0 ∨ deficit H k x=1:=by omega
      rcases e with f|f <;>rw [f] <;>decide
  · rw [sum_eq_sum_iff_of_le b]
    constructor
    · intro t x
      have z:=t x (mem_univ x)
      rw [pow_two] at z
      rcases Nat.eq_zero_or_pos (deficit H k x) with e|e
      · exact .inl e
      · exact .inr (Nat.eq_of_mul_eq_mul_right e z)
    · intro t x _
      rcases t x with e|e <;>simp [e,pow_two]

theorem Moore.range_loss (h : Moore G k) (p : 0<k) (u : subgraph H G) :
    k*mass H k≤lost H ∧ lost H≤(2*k-1)*mass H k ∧
    (lost H=k*mass H k ↔ extreme H k) ∧
    (lost H=(2*k-1)*mass H k ↔ spreadOut H k):=by
  obtain ⟨a,b,c,d⟩:=moments H k
  have i:=h.reach_loss u
  have g : (2*k-1)*mass H k+mass H k=2*k*mass H k:=by
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [←d,←c]
  constructor
  · nlinarith only [i,b]
  refine ⟨by omega,?_,by omega⟩
  constructor <;>intro e <;>linarith only [i,e]

variable {Ω : Type} [Fintype Ω]
def budget (w : Ω→ℝ) (T : Ω→Net V) (k : ℕ) := ∑ j,w j*(mass (T j) k:ℝ)
def risk (w : Ω→ℝ) (T : Ω→Net V) := ∑ j,w j*(lost (T j):ℝ)
theorem weighted (w f g : Ω→ℝ) (pos : ∀ j,0≤w j) (le : ∀ j,f j≤g j) :
    (∑ j,w j*f j)≤∑ j,w j*g j ∧
    ((∑ j,w j*f j)=∑ j,w j*g j ↔ ∀ j,0<w j → f j=g j):=by
  have a (j : Ω) (_ : j∈univ):=mul_le_mul_of_nonneg_left (le j) (pos j)
  refine ⟨sum_le_sum a,?_⟩
  rw [sum_eq_sum_iff_of_le a]
  constructor
  · exact fun h j p=>mul_left_cancel₀ p.ne' (h j (mem_univ _))
  · intro h j _
    rcases (pos j).eq_or_lt with p|p
    · rw [←p,zero_mul,zero_mul]
    · rw [h j p]

theorem Moore.laws (h : Moore G k) (p : 0<k) (T : Ω→Net V) (u : ∀ j,subgraph (T j) G)
    (w : Ω→ℝ) (pos : ∀ j,0≤w j) :
    k*budget w T k ≤ risk w T ∧ risk w T ≤ ((2*k-1:ℕ):ℝ)*budget w T k ∧
    (risk w T=k*budget w T k ↔ ∀ j,0<w j → extreme (T j) k) ∧
    (risk w T=((2*k-1:ℕ):ℝ)*budget w T k ↔ ∀ j,0<w j → spreadOut (T j) k):=by
  have l:=weighted w (fun j=>((k*mass (T j) k:ℕ):ℝ)) (fun j=>(lost (T j):ℝ)) pos
    (fun j=>Nat.cast_le.mpr (h.range_loss p (u j)).1)
  have r:=weighted w (fun j=>(lost (T j):ℝ)) (fun j=>(((2*k-1)*mass (T j) k:ℕ):ℝ)) pos
    (fun j=>Nat.cast_le.mpr (h.range_loss p (u j)).2.1)
  have fac (b : ℕ) : (∑ j,w j*((b*mass (T j) k:ℕ):ℝ))=(b:ℝ)*budget w T k:=by
    unfold budget
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_mul];ring
  rw [fac] at l r
  unfold risk
  refine ⟨l.1,r.1,?_,?_⟩
  · rw [eq_comm,l.2]
    apply forall_congr'
    intro j
    rw [Nat.cast_inj,eq_comm,(h.range_loss p (u j)).2.2.1]
  · rw [r.2]
    apply forall_congr'
    intro j
    rw [Nat.cast_inj,(h.range_loss p (u j)).2.2.2]
#print axioms moments
#print axioms Moore.range_loss
#print axioms Moore.laws
end Shortcuts.Horizon
