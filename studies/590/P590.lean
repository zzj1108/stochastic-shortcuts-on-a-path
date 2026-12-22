import P589
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S590
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S587 Strength
open S583 S588 S589
theorem gap (w : Word G d) (e : wt G d≤98) :
    mass G d≤6 ∨ 30≤mass G d := by
  have r := rare w
  have k := sq (S G.vs (T d))
  apply Classical.byContradiction;intro t
  have q := Int.mul_nonneg (show 0≤mass G d-7 by omega) (show 0≤29-mass G d by omega)
  have a := Int.mul_nonneg (show 0≤mass G d by omega) (show 0≤98-wt G d by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (mass G d) 29] at q
  rw [Int.mul_sub,Int.mul_comm (mass G d) 98] at a
  omega

theorem twoFloor (L : Loose G z f) (i j k : I) (q : delta G z i=0)
    (u : 0<delta G z j) (v : 0<delta G z k) (ne : j≠k)
    (free : ∀ x, x≠j → x≠k → delta G z x=0) : 15≤D G z := by
  obtain ⟨a,b⟩ := exactTwo L i j k q u v ne free
  have c := lower L j i (by intro h;rw [h] at u;omega) (by omega)
  by_cases h : 15≤D G z
  · exact h
  have m := gap (word L j i) (by omega)
  omega

theorem few5 (v : I → Int) (s : ∀ x, v x=0 ∨ 5≤v x) (w : five v≤14)
    (j k : I) (ne : j≠k) (a : 0<v j) (b : 0<v k) :
    ∀ x, x≠j → x≠k → v x=0 := by
  intro x l r
  by_cases u : v x=0
  · exact u
  have low5 (y : I) : (if y=j then 5 else 0)+(if y=k then 5 else 0)+
      (if y=x then 5 else 0) ≤ v y := by
    by_cases t : y=x
    · rw [t,if_neg l,if_neg r,if_pos rfl];have := s x;omega
    rw [if_neg t]
    by_cases f : y=j
    · rw [f,if_pos rfl,if_neg ne];have := s j;omega
    rw [if_neg f]
    by_cases g : y=k
    · rw [g,if_pos rfl];have := s k;omega
    rw [if_neg g];have := s y;omega
  have m := sum5 _ _ low5
  have uj := unit5 j 5;have uk := unit5 k 5;have ux := unit5 x 5
  simp only [five] at m uj uk ux w; omega


theorem anchor (L : Loose G z f) (i : I) (q : delta G z i=0)
    (s : D G z≤14) : Painted G z := by
  have h := large L i q s
  by_cases p : ∀ j, delta G z j=0
  · exact fourOfFive L i (fun j _ => p j)
  obtain ⟨j,u⟩ := Classical.not_forall.mp p
  have hj : 0<delta G z j := by have := h j;omega
  apply fourOfFive L j
  intro k y
  by_cases t : delta G z k=0
  · exact t
  have hk : 0<delta G z k := by have := h k;omega
  have a := twoFloor L i j k q hj hk (Ne.symm y) (few5 _ h s j k (Ne.symm y) hj hk)
  omega
#print axioms gap
#print axioms twoFloor
#print axioms anchor
end S590
