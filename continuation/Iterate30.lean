import Invariant30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p : ℝ} {u : Output4}

def seed30 : Output4 := (1/5,72/100,79/100,86/100)
def walk30 (n : ℕ) (p : ℝ) : Output4 :=
  Nat.rec (motive:=fun _=>Output4) seed30 (fun _ w=>free30 p w) n
theorem walk_succ30 (n : ℕ) (p : ℝ) : walk30 (n+1) p=free30 p (walk30 n p) := rfl

theorem seed_mem30 : Block30 seed30 := by norm_num [Block30,Cell30,seed30]

theorem walk_mem30 (hp : Range30 p) (n : ℕ) : Block30 (walk30 n p) := by
  induction n with
  | zero => exact seed_mem30
  | succ n h => exact free_maps30 hp h

theorem seed_close30 (h : Block30 u) : dist30 seed30 u ≤ 1/10 := by
  obtain ⟨a0,a1,x0,x1,y0,y1,z0,z1⟩:=h
  simp only [near30,seed30,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem walk_bound30 (hp : Range30 p) (n : ℕ) :
    dist30 (walk30 n p) (site30 p) ≤ 1/10*(3/4)^n := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using seed_close30 (member30 hp)
  | succ n h =>
    have k:=free_lip30 hp (walk_mem30 hp n) (member30 hp)
    rw [fixed30 hp,←walk_succ30] at k
    rw [pow_succ]
    linarith only [k,h]

theorem residual30 (hp : Range30 p) (hu : Block30 u) :
    dist30 u (site30 p) ≤ 4*dist30 u (free30 p u) := by
  have k:=free_lip30 hp hu (member30 hp)
  rw [fixed30 hp] at k
  linarith only [k,dist_triangle30 u (free30 p u) (site30 p)]

theorem walk_gap30 (hp : Range30 p) (n : ℕ) :
    |(walk30 n p).2.2.2-(walk30 n p).2.2.1-spacing30 p| ≤ 1/5*(3/4)^n := by
  obtain ⟨_,_,l,r⟩:=near30.mp (walk_bound30 hp n)
  unfold spacing30 high30 mid30
  rw [abs_le] at l r ⊢
  constructor <;> linarith only [l,r]

#print axioms walk_mem30
#print axioms walk_bound30
#print axioms residual30
#print axioms walk_gap30
end
end LimitPath
