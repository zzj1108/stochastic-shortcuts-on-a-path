import P583
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S584
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S582 S583

theorem rotate (w : Word G d) : Word G (fun x => 2*d x) := by
  intro x
  rw [timesA];dsimp only;have := w x;omega

theorem turn (G : Graph V) (d : V → Int) :
    wt G (fun x => 2*d x)=wt G d ∧
    mass G (fun x => 2*d x)=wt G d-mass G d := by
  have e (x : V) : U (fun y => 2*d y) x=U d x ∧
      H (fun y => 2*d y) x=U d x-H d x := by
    have q : d x%5=0 ∨ d x%5=1 ∨ d x%5=2 ∨ d x%5=3 ∨ d x%5=4 := by omega
    have t : (2*d x)%5=2*(d x%5)%5 := by omega
    rcases q with a|a|a|a|a <;> simp [U,H,T,t,a]
  unfold mass wt
  rw [funext (fun x => (e x).1),funext (fun x => (e x).2),sub]
  exact ⟨rfl,rfl⟩

theorem multi (w : Word G d) (e : wt G d=90) (p : 0<mass G d) : 6≤mass G d := by
  obtain ⟨x,hx⟩ : ∃ x, T d x≠0 := by
    apply Classical.byContradiction;intro t
    have z (x : V) : T d x=0 := Classical.byContradiction (fun a => t ⟨x,a⟩)
    have b : H d=fun _ => 0 := by funext y;simp [H,z]
    unfold mass at p
    rw [b,fixed,Int.mul_zero] at p;omega
  have q := (digit d x).1
  have ux : U d x=1 ∧ R d x=0 ∧ (T d x=1 ∨ T d x= -1) := by omega
  have j := (inside90 w e x ux.1).2
  rw [ux.2.1,Int.zero_mul,Int.zero_add] at j
  let v := fun y => H d y+T d x*T d y
  have k (y : V) : 0≤v y := by
    unfold v H
    rcases (digit d y).1 with ⟨_,_,b⟩|⟨_,⟨_,b⟩|⟨_,b|b⟩⟩ <;> rcases ux.2.2 with a|a <;> rw [a,b] <;> decide
  have l (y : V) : T d x*T d y≤H d y := by
    unfold H
    rcases (digit d y).1 with ⟨_,_,b⟩|⟨_,⟨_,b⟩|⟨_,b|b⟩⟩ <;> rcases ux.2.2 with a|a <;> rw [a,b] <;> decide
  have low (y : V) : 2*(G.a x y*(T d x*T d y))+(if x=y then v y else 0) ≤ v y := by
    split
    · next a => subst y;rw [G.loop];omega
    · have a := l y
      have u := k y
      rcases G.bit x y with t|t
      · rw [t,Int.zero_mul];omega
      · rw [t,Int.one_mul];unfold v;omega
  have b := mono G.vs low
  rw [add,scale,point G.vs x v G.nodup,if_pos (G.all x)] at b
  have g : v x=2 := by unfold v H;rcases ux.2.2 with a|a <;> rw [a] <;> decide
  change 2*A G (fun y => T d x*T d y) x + v x ≤ S G.vs (fun y => H d y+T d x*T d y) at b
  rw [timesA,j,g,add,scale,(balance90 w e).2.1,Int.mul_zero] at b
  unfold mass;omega

theorem side (w : Word G d) (e : wt G d=90) (h : mass G d≤45) : mass G d=0 := by
  have k := rare w
  rw [e] at k
  have t := sq (S G.vs (T d))
  have l : 0≤mass G d := pos G.vs _ (fun x => sq (T d x))
  by_cases a : mass G d=0
  · exact a
  have z := multi w e (by omega)
  have u := Int.mul_nonneg (show 0≤mass G d-6 by omega) (show 0≤45-mass G d by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (mass G d) 45] at u
  omega

theorem pure90 (w : Word G d) (e : wt G d=90) : mass G d=0 ∨ mass G d=90 := by
  by_cases a : mass G d≤45
  · exact Or.inl (side w e a)
  obtain ⟨k,j⟩ := turn G d
  have v := side (rotate w) (k.trans e) (by omega)
  omega

#print axioms rotate
#print axioms multi
#print axioms pure90
end S584
