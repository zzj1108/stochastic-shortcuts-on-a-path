import P581
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S582
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}

theorem balance90 (w : Word G d) (e : wt G d=90) :
    S G.vs (R d)=0 ∧ S G.vs (T d)=0 ∧ ∀ x, loss G d x=0 := by
  have t := account G d
  rw [e] at t
  unfold imbal at t
  have q := pos G.vs _ (valid w)
  have a := sq (S G.vs (R d))
  have b := sq (S G.vs (T d))
  have k (x : Int) (h : x*x=0) : x=0 := (Int.mul_eq_zero.mp h).elim id id
  exact ⟨k _ (by omega),k _ (by omega),fun x =>
    vanish G.vs _ (valid w) (by omega) x (G.all x)⟩

theorem rigidity (_w : Word G d) (x : V) (h : U d x=1) :
    2*((A G (U d) x-2)*(A G (U d) x-2))+
    3*(A G (U d) x-(R d x*A G (R d) x+T d x*A G (T d) x)) ≤ loss G d x := by
  have v := rad (lift G d x).1
  unfold loss
  rw [h,Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (A G (U d) x) 2]
  omega

theorem inside90 (w : Word G d) (e : wt G d=90) (x : V) (h : U d x=1) :
    A G (U d) x=2 ∧ R d x*A G (R d) x+T d x*A G (T d) x=2 := by
  have k := rigidity w x h
  rw [(balance90 w e).2.2 x] at k
  have z := sq (A G (U d) x-2)
  have v := (lift G d x).1
  unfold Profile at v
  have u : R d x*A G (R d) x+T d x*A G (T d) x≤ A G (U d) x := by
    rcases (digit d x).1 with ⟨_,a,b⟩|⟨_,⟨a|a,b⟩|⟨a,b|b⟩⟩ <;> rw [a,b] <;> omega
  have a : (A G (U d) x-2)*(A G (U d) x-2)=0 := by omega
  rcases Int.mul_eq_zero.mp a with b|b <;> omega

theorem exterior90 (w : Word G d) (e : wt G d=90) (x : V) (h : U d x=0) :
    A G (U d) x=0 ∨ A G (U d) x=2 ∨ A G (U d) x=3 ∨ A G (U d) x=5 := by
  have a := (balance90 w e).2.2 x
  have v := (lift G d x).1
  have t := rad v
  unfold Profile at v
  have m := sq (A G (R d) x)
  have n := sq (A G (T d) x)
  have s : R d x=0 ∧ T d x=0 := by
    rcases (digit d x).1 with q|q
    · exact q.2
    · have := q.1;omega
  unfold loss at a
  rw [h,s.1,s.2] at a
  by_cases y : 6≤A G (U d) x
  · have k := Int.mul_nonneg (show 0≤A G (U d) x - 6 by omega)
      (show 0≤A G (U d) x by omega)
    rw [Int.sub_mul] at k;omega
  have u : A G (U d) x ≠ 1 := by intro c;rw [c] at a;omega
  have b : A G (U d) x ≠ 4 := by intro c;rw [c] at a;omega
  omega

#print axioms balance90
#print axioms inside90
#print axioms exterior90
end S582
