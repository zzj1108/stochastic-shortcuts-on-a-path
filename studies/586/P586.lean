import P585
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S586
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S582 S585
def Z (G : Graph V) (d : V → Int) (x : V) := (A G (R d) x-2*R d x)/5

theorem lift90 (w : Word G d) (e : wt G d=90) (t : T d=fun _ => 0) (x : V) :
    A G (R d) x=2*R d x+5*Z G d x ∧
    R d x*Z G d x=0 ∧ Z G d x*Z G d x=N G d 5 x := by
  have m := congruent w x
  have v := (lift G d x).1
  have a : A G (T d) x=0 := by simp [A,t,fixed]
  have b : T d x=0 := congrFun t x
  unfold Profile at v
  have u := shape w e t x
  have k : A G (R d) x=2*R d x+5*Z G d x := by unfold Z;omega
  refine ⟨k,?_⟩
  unfold N
  by_cases h : A G (U d) x=5
  · have g : R d x=0 := by have := (digit d x).1;omega
    rw [if_pos h,g]
    have c : Z G d x=1 ∨ Z G d x= -1 := by omega
    rcases c with c|c <;> rw [c] <;> decide
  · have c : Z G d x=0 := by have := (digit d x).1;omega
    simp [c,h]

theorem dual (r u : V → Int) (h : S G.vs r=0) (k : ∀ x, A G r x=2*r x+5*u x) :
    S G.vs u=0 ∧ ∀ x, A G u x=10*r x-3*u x := by
  constructor
  · have v := totalA G r
    rw [funext k,add,scale,scale] at v;omega
  · intro x
    have v := linearWalk G r x
    rw [funext k,plusA,timesA,timesA,k] at v
    dsimp only at v
    omega

theorem norm (r u : V → Int) (h : S G.vs r=0) (k : ∀ x, A G r x=2*r x+5*u x)
    (l : ∀ x, r x*u x=0) : dot G u u=2*dot G r r := by
  have v := pairing G r u
  have b := (dual (G:=G) r u h k).2
  unfold dot at v ⊢
  simp only [k,b,Int.mul_add,Int.mul_left_comm _ 2,Int.mul_left_comm _ 5,Int.mul_comm (u _) (r _),Int.mul_sub,Int.mul_assoc,Int.mul_left_comm _ 10,
    Int.mul_left_comm _ 3,l,Int.mul_zero,Int.zero_add,Int.sub_zero,scale] at v
  omega

#print axioms lift90
#print axioms dual
#print axioms norm
end S586
