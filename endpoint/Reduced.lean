import Numerics
set_option autoImplicit false
namespace EndPell
open Pell
abbrev Point := Int × Int
def good (v : Point) := 0<v.1 ∧ 0≤v.2 ∧ 0<norm v.1 v.2
def seed (v : Point) := good v ∧ 3*v.2<2*v.1

def flip (v : Point) : Point := (v.1+2*v.2,v.1+v.2)
def back (v : Point) : Point := (3*v.1-4*v.2,3*v.2-2*v.1)

theorem flip_norm (z w : Int) : norm (flip (z,w)).1 (flip (z,w)).2 = -norm z w := by
  have two (x : Int) : 2*x=x+x := by omega
  simp only [flip,norm,two,Int.mul_add,Int.add_mul]
  rw [Int.mul_comm w z]
  omega

theorem flip_twice (s : Point) : flip (flip s) = step s := by
  simp only [flip,step,Prod.mk.injEq];omega
theorem backward (s : Point) : step (back s)=s := by
  apply Prod.ext <;> simp only [back,step] <;> omega
theorem left_inverse (s : Point) : back (step s)=s := by
  apply Prod.ext <;> simp only [back,step] <;> omega

theorem step_good {s : Point} (h : good s) : good (step s) ∧ ¬ seed (step s) := by
  have nor := step_norm s
  rcases h with ⟨a,b,c⟩
  have hg : good (step s) := by
    refine ⟨?_,?_,nor.symm ▸ c⟩ <;> simp only [step] <;> omega
  refine ⟨hg,fun g => ?_⟩
  have q := g.2
  simp only [step] at q
  omega

private theorem steep {z w : Int} (a : 0<z) (b : 0≤w) (c : 0<norm z w) :
    4*w<3*z := by
  apply Classical.byContradiction; intro h
  have hz := Int.mul_le_mul_of_nonneg_right (show 3*z≤4*w by omega) (Int.le_of_lt a)
  have hw := Int.mul_le_mul_of_nonneg_right (show 3*z≤4*w by omega) b
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm w z] at hz
  rw [Int.mul_assoc,Int.mul_assoc] at hw
  have nn := Int.mul_nonneg b b
  unfold norm at c
  omega

theorem descend {s : Point} (h : good s) (notSeed : ¬seed s) :
    good (back s) ∧ (back s).1.toNat < s.1.toNat := by
  have hn : 2*s.1≤3*s.2 := by
    have na : ¬3*s.2<2*s.1 := fun opp => notSeed ⟨h,opp⟩
    omega
  rcases h with ⟨a,b,c⟩
  have bd := steep a b c
  have nor := step_norm (back s)
  rw [backward] at nor
  have pos : 0<norm (back s).1 (back s).2 := by omega
  refine ⟨⟨?_,?_,pos⟩,?_⟩ <;> simp only [back] <;> omega

theorem reduce (v : Point) (h : good v) :
    ∃ s k, seed s ∧ orbit s k=v := by
  by_cases hs : seed v
  · exact ⟨v,0,hs,rfl⟩
  · obtain ⟨s,k,hk,eq⟩ := reduce (back v) (descend h hs).1
    exact ⟨s,k+1,hk,by rw [orbit,eq,backward]⟩
termination_by v.1.toNat
decreasing_by exact (descend h hs).2

theorem orbit_good {s : Point} (h : seed s) (k : Nat) : good (orbit s k) := by
  induction k with
  | zero => exact h.1
  | succ k ih => exact (step_good ih).1

theorem unique {s t : Point} (a : seed s) (b : seed t) (k j : Nat)
    (he : orbit s k=orbit t j) : s=t ∧ k=j := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨he,rfl⟩
    | succ j =>
      change s=step (orbit t j) at he
      exact False.elim ((step_good (orbit_good b j)).2 (he ▸ a))
  | succ k ih =>
    cases j with
    | zero =>
      change step (orbit s k)=t at he
      exact False.elim ((step_good (orbit_good a k)).2 (he.symm ▸ b))
    | succ j =>
      have eq := congrArg back he
      rw [orbit,orbit,left_inverse,left_inverse] at eq
      have u := ih j eq
      exact ⟨u.1,congrArg Nat.succ u.2⟩

theorem finite_seed_bound {s : Point} (h : seed s) :
    s.1*s.1≤9*norm s.1 s.2 ∧ s.2*s.2≤4*norm s.1 s.2 := by
  have y := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h.2) h.1.2.1
  have x := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h.2) (Int.le_of_lt h.1.1)
  rw [Int.mul_assoc,Int.mul_assoc] at y
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm s.2 s.1] at x
  unfold norm
  omega
#print axioms reduce
#print axioms unique
#print axioms flip_norm
#print axioms finite_seed_bound
end EndPell
