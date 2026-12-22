import P587
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S588
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S587 Strength
theorem split4 {a : Int} (ha : 0≤a ∧ a≤4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
theorem fullbound (L : Loose G z f) (i j : I) (q : delta G z i=0) (ne : j≠i) :
    wt G (diff f j i) ≤ 10*delta G z j + 3*D G z := by
  have k (x : V) : U (diff f j i) x ≤
      diff f j i x*diff f j i x-3*(f j x-f j x*f i x)+3*(Q z x-f i x) := by
    by_cases h : z x=.mixed
    · have p : f i x=0 ∨ f i x=1 := by have := full L i q x;have := L.range i x;omega
      have u : Q z x=1 := by simp [Q,ind,h]
      unfold U diff;rw [u]
      rcases split4 (L.range j x) with a|a|a|a|a <;> rcases p with t|t <;> rw [a,t] <;> decide
    · simp [U,diff,L.off j x h,L.off i x h,Q,ind,h]
  have m := mono G.vs k
  have a := dist L j i ne
  have b := cross L j i ne
  have c := (moments L j).1
  have d := (moments L i).1
  unfold wt;unfold dot at a b
  simp only [add,sub,scale,total L] at m
  omega

theorem large (L : Loose G z f) (i : I) (q : delta G z i=0) (s : D G z≤14)
    (j : I) : delta G z j=0 ∨ 5≤delta G z j := by
  by_cases y : j=i
  · exact Or.inl (y.symm ▸ q)
  have a := nonneg L j
  by_cases t : delta G z j=0
  · exact Or.inl t
  have b := lower L j i y (by omega)
  have c := fullbound L i j q y
  omega

#print axioms fullbound
#print axioms large
end S588
