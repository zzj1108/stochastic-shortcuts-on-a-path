import P590
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S591
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S587 Strength
open S583 S588
def K (d : V → Int) (x : V) := 3*U d x+2*(d x*d x)-6*H d x
def slope (a : Int) : Int := if a=0 then -5 else if a=2 then 5 else 0
theorem scalar (a b : Int) (ha : 0≤a ∧ a≤4) (hb : 0≤b ∧ b≤4) :
    4*K (fun _ : Unit => a-b) () ≤
    20*((b-1)*(b-1))+15*((a-1)*(a-1))+slope a*(4*(b-1)+(a-1)) := by
  rcases split4 ha with v|v|v|v|v <;> rcases split4 hb with u|u|u|u|u <;>
    subst a <;> subst b <;> decide

theorem rowCost (L : Loose G z f) (i : I) (x : V) :
    five (fun j => K (diff f i j) x) ≤
    5*five (fun j => g z f j x*g z f j x)+10*(g z f i x*g z f i x) := by
  let u := g z f i x
  let l := slope (f i x)
  let v := 35*(u*u)+l*(5*u)
  have a (j : I) : 4*K (diff f i j) x+(if j=i then v else 0) ≤
      20*(g z f j x*g z f j x)+15*(u*u)+l*(4*g z f j x+u) := by
    by_cases t : j=i
    · subst j
      have c : K (diff f i i) x=0 := by simp [K,U,diff,H,T]
      rw [c,if_pos rfl]
      change 4*0+v ≤ 20*(u*u)+15*(u*u)+l*(4*u+u)
      rw [show 4*u+u=5*u by omega];unfold v;omega
    rw [if_neg t,Int.add_zero]
    by_cases q : z x=.mixed
    · unfold u g l;rw [show Q z x=1 by simp [Q,ind,q]]
      exact scalar _ _ (L.range i x) (L.range j x)
    · simp [K,U,H,T,diff,u,g,Q,ind,L.off i x q,L.off j x q,q]
  have k := sum5 _ _ a
  have h := unit5 i v
  have m : five (fun j => g z f j x)=0 := by
    have t := L.row x;simp only [five,g] at t ⊢;omega
  simp only [five] at k h m ⊢
  simp only [Int.mul_add] at k
  have b := congrArg (fun y : Int => l*y) m
  simp only [Int.mul_add,Int.mul_zero] at b
  unfold v at h k
  simp only [Int.mul_left_comm l 5] at h k
  simp only [Int.mul_left_comm l 4] at k
  unfold u at h k
  omega

#print axioms scalar
#print axioms rowCost
end S591
