import P591
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S592
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S587 Strength
open S583 S588 S590 S591
def charge (G : Graph V) (f : I → V → Int) (i j : I) := S G.vs (K (diff f i j))
theorem budget (L : Loose G z f) (i : I) :
    five (charge G f i) ≤ 110*D G z+150*delta G z i := by
  have a := mono G.vs (rowCost L i)
  have k (j : I) := center L j
  unfold dot at k
  simp only [five,add,scale,k] at a
  simp only [D,five,charge] at a ⊢
  omega

theorem pay (L : Loose G z f) (i j : I) (ne : i≠j) (e : delta G z i+delta G z j=5) :
    461≤charge G f i j := by
  have c (x : V) : U (diff f i j) x+3*H (diff f i j) x ≤ diff f i j x*diff f i j x := by
    unfold U H T diff
    rcases split4 (L.range i x) with h|h|h|h|h <;>
      rcases split4 (L.range j x) with g|g|g|g|g <;> rw [h,g] <;> decide
  have a := mono G.vs c
  rw [add,scale] at a
  have b := dist L i j ne
  unfold dot at b
  have m := lower L i j ne (by omega)
  unfold wt at m
  unfold charge K
  rw [sub,add,scale,scale,scale]
  by_cases t : wt G (diff f i j)≤92
  · have r := gap (word L i j) (by omega)
    unfold wt at t;unfold mass at r;omega
  · unfold wt at t;omega

theorem pick (v : I → Int) (p : ∀ i, 0<v i)
    (r : ∀ i j, i≠j → 5≤v i+v j) (s : five v≤14) :
    ∃ i, v i=2 ∧ ∀ j, i≠j → v j=3 := by
  obtain ⟨i,a⟩ : ∃ i, v i≤2 := by
    apply Classical.byContradiction;intro h
    have t (i : I) : 3≤v i := by have b : ¬ v i≤2 := fun b => h ⟨i,b⟩;omega
    have y := sum5 _ _ t
    simp only [five] at s y;omega
  have f (j : I) : (if j=i then v i else 0)+(5-v i)-(if j=i then 5-v i else 0) ≤ v j := by
    by_cases h : j=i
    · rw [h,if_pos rfl,if_pos rfl];omega
    rw [if_neg h,if_neg h];have := r j i h;omega
  have y := sum5 _ _ f
  have u := unit5 i (v i)
  have t := unit5 i (5-v i)
  have b := p i
  simp only [five] at s y u t
  have m : v i=2 := by omega
  refine ⟨i,m,?_⟩
  intro j ne
  have l := r i j ne
  by_cases h : v j=3
  · exact h
  have k (x : I) : 3-(if x=i then 1 else 0)+(if x=j then 1 else 0)≤v x := by
    by_cases c : x=i
    · rw [c,if_pos rfl,if_neg ne];omega
    rw [if_neg c];have := r x i c
    split
    · next e => rw [e];omega
    · omega
  have q := sum5 _ _ k
  have w := unit5 i 1;have z := unit5 j 1
  simp only [five] at q w z;omega

theorem existsFull (L : Loose G z f) (s : D G z≤14) : ∃ i, delta G z i=0 := by
  apply Classical.byContradiction;intro h
  have p (i : I) : 0<delta G z i := by
    have t : delta G z i≠0 := fun b => h ⟨i,b⟩
    have := nonneg L i;omega
  have r (i j : I) (n : i≠j) : 5≤delta G z i+delta G z j := by
    have a := lower L i j n (by have := p i;have := p j;omega)
    have b := envelope L i j;omega
  obtain ⟨i,q,a⟩ := pick _ p r s
  have k (j : I) : 461-(if j=i then 461 else 0)≤charge G f i j := by
    by_cases y : j=i
    · rw [y,if_pos rfl];have c : K (diff f i i)=fun _ => 0 := by funext x;simp [K,diff,U,H,T]
      unfold charge;rw [c,fixed,Int.mul_zero];decide
    rw [if_neg y,Int.sub_zero]
    exact pay L i j (Ne.symm y) (by have := a j (Ne.symm y);omega)
  have b := budget L i
  have w := sum5 _ _ k
  have t := unit5 i 461
  simp only [five] at w t b;omega
#print axioms budget
#print axioms pay
#print axioms existsFull
end S592
