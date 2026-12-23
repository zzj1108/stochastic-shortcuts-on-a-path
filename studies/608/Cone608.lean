import Moment608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Cone608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


structure State (k t l e b c : Int) : Prop where
  kk : 0≤k ∧ k≤3
  hits : 0≤t ∧ 0≤l
  E : 0≤e ∧ e≤fac t
  B : 0≤b ∧ b≤fac l
  C : 0≤c ∧ c≤b
  floor : 2*(t-(if k=0 then 1 else k))≤e
def test (high : Bool) (k t l e b c : Int) :=
  if k=0 then (if high then 6 else 3)*(t*l)-fac l+b+c
  else 6*fac t+(if k=1 then 12 else if k=2 then 7 else -3)*(t*l)-
    (if k=1 then 4 else 9)*fac l-15*e+4*b+c
def cash (k e b c : Int) := 6*(e+b)+(if k=0 then 0 else 9*e)-c
variable {k t l e d c : Int} {high : Bool}
theorem mixed (g : State k t l e d c) (h : Bool) :
    test h k t l e d c≤6*fac (t+l)-cash k e d c := by
  have := Int.mul_nonneg g.hits.1 g.hits.2
  have := g.B;have := g.E
  rw [addFac];unfold test cash
  by_cases u : k=0
  · rw [if_pos u,if_pos u];cases h <;> simp <;> omega
  rw [if_neg u,if_neg u];by_cases a : k=1
  · rw [if_pos a,if_pos a];omega
  rw [if_neg a,if_neg a];split <;> omega
theorem monochrome (g : State k t l e d c) (s : t+l=5) (w : high=true → l≤1) :
    test high k t l e d c≤cash k e d c := by
  obtain ⟨u,y,a,b,m,v⟩ := g
  have z : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  have p0 : l=5-t := by omega
  subst l
  rcases q with q|q|q|q <;> subst k <;> rcases z with j|j|j|j|j|j <;> subst t <;>
    simp [cash,test,fac] at * <;> first | omega | cases high <;> simp at * <;> omega
theorem common (g : State k t l e d c) (s : t+l=5) (v : e+d=20) (w : c=0) (h : Bool) :
    test h k t l e d c≤0 := by
  have := g.hits;have := g.E;have := g.B
  have z : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  have p0 : l=5-t := by omega
  subst l
  rcases z with j|j|j|j|j|j <;> subst t <;> simp only [fac] at * <;> first | omega | skip
  all_goals cases h <;> simp [test,fac] <;> split <;> first | omega | split <;> omega
theorem evalSmall (k y n z : Int) (a : 1≤k ∧ k≤3) (b : 10*(6-2*k)≤4*y+2*n)
    (m : z=3*k) :
    50≤test false k z (11-z) (6*k) y (2*n) := by
  subst z;have w : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases w with t|t|t <;> subst k <;> simp [test,fac] <;> omega
theorem evalWide (m y n : Int) (a : 4≤m ∧ m≤10) (b : 4*(7-m)≤y+2*n) (q : 0≤y+2*n) :
    50≤test (decide (m=10)) 0 m (11-m) (fac m) y (2*n) := by
  have d : m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  rcases d with t|t|t|t|t|t|t <;> subst m <;> simp [test,fac] <;> omega

#print axioms mixed
#print axioms monochrome
#print axioms common
#print axioms evalSmall
#print axioms evalWide
end Cone608
