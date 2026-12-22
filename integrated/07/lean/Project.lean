import Transfer
set_option autoImplicit false
namespace Exterior
open Transport
variable {V : Type}

def dot (l : List V) (v w : V → Int) := S l (fun i => v i * w i)
structure Symmetric (l : List V) (A : (V → Int) → V → Int) : Prop where
  linear : ∀ (x y : V → Int) (a b : Int) i,
    A (fun j => a*x j+b*y j) i = a*A x i+b*A y i
  dual : ∀ x y, dot l (A x) y = dot l x (A y)

variable {A : (V → Int) → V → Int} {l : List V}

theorem perpendicular (op : Symmetric l A) (x y : V → Int) (r s : Int)
    (h : r ≠ s) (hx : ∀ i, A x i = r * x i) (hy : ∀ i, A y i = s * y i) : dot l x y = 0 := by
  have t := op.dual x y
  unfold dot at *
  simp only [hx,hy,Int.mul_assoc,Int.mul_left_comm (x _) s,scale] at t
  exact Classical.byContradiction (fun hn => h (Int.eq_of_mul_eq_mul_right hn t))

theorem split (op : Symmetric l A) (v : V → Int)
    (cubic : ∀ i, A (A (A v)) i + 2*A (A v) i - 55*A v i - 56*v i = 0) :
    ∃ x y z : V → Int,
      (∀ i, x i = 56*v i - A (A v) i - A v i) ∧
      (∀ i, A x i = -1*x i) ∧ (∀ i, A y i = 7*y i) ∧ (∀ i, A z i = -8*z i) ∧
      (∀ i, 15*x i + y i + z i = 840*v i) ∧
      dot l x y = 0 ∧ dot l x z = 0 ∧ dot l y z = 0 := by
  let t := fun i => 1*A (A v) i + 1*A v i
  let x := fun i => 56*v i + (-1)*t i
  let y := fun i => 1*A t i + 8*t i
  let z := fun i => 7*t i + (-1)*A t i
  have xt (i) : A x i = -1*x i := by
    have h := cubic i
    simp only [x,t,op.linear]
    omega
  have tx (i) : A t i = 56*A v i + 1*x i := by
    have h := cubic i
    simp only [x,t,op.linear]
    omega
  have tt (i) : A (A t) i = 56*t i - A t i := by
    rw [show A t = _ from funext tx,op.linear,xt]
    simp only [t,Int.one_mul]
    omega
  have yt (i) : A y i = 7*y i := by
    unfold y
    rw [op.linear,tt];omega
  have zt (i) : A z i = -8*z i := by
    unfold z
    rw [op.linear,tt];omega
  refine ⟨x,y,z,?_,xt,yt,zt,?_,perpendicular op x y (-1) 7 (by decide) xt yt,
    perpendicular op x z (-1) (-8) (by decide) xt zt,
    perpendicular op y z 7 (-8) (by decide) yt zt⟩
  · intro i; unfold x t; omega
  · intro i; unfold x y z; omega
#print axioms perpendicular
#print axioms split
end Exterior
