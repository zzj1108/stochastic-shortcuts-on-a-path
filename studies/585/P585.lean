import P584
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S585
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S582 S583
def N (G : Graph V) (d : V → Int) (n : Int) (x : V) : Int :=
  if A G (U d) x=n then 1 else 0

theorem shape (w : Word G d) (e : wt G d=90) (t : T d=fun _ => 0) (x : V) :
    (A G (U d) x=0 ∨ A G (U d) x=2 ∨ A G (U d) x=5) ∧
    (U d x=1 → A G (U d) x=2) := by
  refine ⟨?_,fun h => (inside90 w e x h).1⟩
  rcases (digit d x).1 with ⟨q,r,b⟩|⟨q,_⟩
  · have k := exterior90 w e x q
    have m := congruent w x
    have v := (lift G d x).1
    have a : A G (T d) x=0 := by simp [A,t,fixed]
    unfold Profile at v
    omega
  · exact Or.inr (Or.inl (inside90 w e x q).1)

theorem census (w : Word G d) (e : wt G d=90) (t : T d=fun _ => 0) :
    S G.vs (N G d 5)=180 ∧ S G.vs (N G d 2)=2115 ∧ S G.vs (N G d 0)=955 := by
  have k (x : V) :
      N G d 0 x+N G d 2 x+N G d 5 x=1 ∧
      A G (U d) x=2*N G d 2 x+5*N G d 5 x ∧
      A G (U d) x*A G (U d) x=4*N G d 2 x+25*N G d 5 x ∧
      U d x*A G (U d) x=2*U d x ∧ U d x*U d x=U d x := by
    have a : U d x=0 ∨ U d x=1 := by unfold U;split <;> simp
    have b := shape w e t x
    unfold N
    rcases a with h|h
    · rcases b.1 with c|c|c <;> rw [h,c] <;> decide
    · rw [b.2 h,h];decide
  have a := totalA G (U d)
  have b := energy G (U d)
  have c := congrArg (S G.vs) (funext (fun x => (k x).1))
  unfold dot at b
  unfold wt at e
  rw [funext (fun x => (k x).2.1),add,scale,scale] at a
  rw [funext (fun x => (k x).2.2.1),funext (fun x => (k x).2.2.2.1),
    funext (fun x => (k x).2.2.2.2),add,scale,scale,scale,e] at b
  simp only [add,fixed,G.size] at c
  omega
#print axioms shape
#print axioms census
end S585
