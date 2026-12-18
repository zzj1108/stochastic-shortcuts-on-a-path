import RealBranch29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

/-- The real physical endpoints. The values outside the disk are irrelevant. -/
def site29 (p : ℝ) := position28 p (realBranch29 p)
def hub29 (p : ℝ) := (site29 p).1
def low29 (p : ℝ) := (site29 p).2.1
def mid29 (p : ℝ) := (site29 p).2.2.1
def high29 (p : ℝ) := (site29 p).2.2.2
def layout29 (p : ℝ) := triple (hub29 p) (low29 p) (mid29 p) (high29 p)

def Range29 (p : ℝ) := 0<p ∧ p≤1/8
def Region29 (a x y z : ℝ) :=
    19/100 ≤ a ∧ a ≤ 9/40 ∧ 69/100 ≤ x ∧ x < y ∧
    77/100 ≤ y ∧ y ≤ 81/100 ∧ 79/100 ≤ z ∧ z ≤ 93/100

theorem critical29 (hp : Range29 p) :
    Critical p (hub29 p) (low29 p) (mid29 p) (high29 p) := by
  have g:=gradient_id28 p (realBranch29 p)
  rw [real_fixed29 hp.1.le hp.2,sub_self,smul_zero] at g
  exact ⟨congrArg (fun t:Output4 => t.1) g,congrArg (fun t:Output4 => t.2.1) g,
    congrArg (fun t:Output4 => t.2.2.1) g,congrArg (fun t:Output4 => t.2.2.2) g⟩

theorem v_bounds29 : 1/2<V ∧ V<51/100 := by
  unfold V τ;constructor <;> linarith only [sqrt29.1,sqrt29.2]

theorem region29 (hp : Range29 p) :
    Region29 (hub29 p) (low29 p) (mid29 p) (high29 p) := by
  obtain ⟨a,x,y,z⟩:=real_box29 hp.1.le hp.2
  rw [abs_le] at a x y z
  have u:=hp.1
  have v:=hp.2
  have t:=mul_le_mul_of_nonneg_left v u.le
  have b : p^2≤1/64 := by nlinarith only [t,v]
  have d (s k : ℝ) (h : -k ≤ s ∧ s ≤ k) : -k*p^2≤p*(p*s) ∧ p*(p*s)≤k*p^2 := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h.1 (sq_nonneg p)]
    · linarith only [mul_le_mul_of_nonneg_right h.2 (sq_nonneg p)]
  have c:=d _ 1 a
  have f:=d _ 2 x
  have g:=d _ 1 y
  have j:=d _ 4 z
  have ab : 207/1000 < A ∧ A < 208/1000 ∧ 792/1000 < B ∧ B < 793/1000 := by
    unfold A B τ
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [sqrt29.1,sqrt29.2]
  have l:=mul_lt_mul_of_pos_left v_bounds29.1 u
  have r:=mul_lt_mul_of_pos_left v_bounds29.2 u
  simp only [Region29,hub29,low29,mid29,high29,site29,position28]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [c,f,g,j,ab,l,r,t,b,u,v,sq_nonneg p]
#print axioms critical29
#print axioms region29
end
end LimitPath
