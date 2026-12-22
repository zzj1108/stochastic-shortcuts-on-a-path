import P597
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S598
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
open S594
open S595 S597
theorem tail (H : Painted G z) (i : I) (x : V) (e : F z x=1) :
    w G z x*w G z x+15*w G z x+15*E G z i≤520 := by
  have c (y : V) : (if x=y then tax G z y else 0)-2*(G.a x y*w G z y)≤tax G z y := by
    split
    · next h => subst y;rw [G.loop];omega
    · have k := gap (w G z y)
      have t := gap (w G z y+1)
      rw [Int.add_sub_cancel,Int.add_mul,Int.one_mul] at t
      unfold tax
      rw [Int.mul_sub,Int.mul_one] at k ⊢
      rcases G.bit x y with a|a <;> rw [a] <;> omega
  have t := mono G.vs c
  rw [sub,point G.vs x _ G.nodup,if_pos (G.all x),scale,account H i] at t
  change tax G z x-2*A G (w G z) x ≤ _ at t
  have m : R z x=0 := by
    have p := parts z x;have k : 0≤C z x := by unfold C ind;split <;> decide
    have l : 0≤R z x := by rw [evalR];cases z x <;> simp
    omega
  rw [transport H,e,m] at t
  unfold tax at t;rw [Int.mul_sub,Int.mul_one] at t;omega

theorem top (H : Painted G z) (i : I) (b : E G z i=28) (x : V) : w G z x≤5 := by
  by_cases q : F z x=1
  · have k := tail H i x q
    apply Classical.byContradiction;intro y
    have a := Int.mul_nonneg (show 0≤w G z x-6 by omega) (show 0≤w G z x by omega)
    rw [Int.sub_mul] at a;omega
  · unfold F at q;rw [evalB] at q;cases t : z x <;> simp [w,t,Q,ind] at q ⊢

theorem isolated (H : Painted G z) (i : I) (b : E G z i=28)
    (x : V) (e : w G z x=5) (y : V) (n : y≠x) : w G z y=0 ∨ w G z y=1 := by
  let r := fun a => if x=a then tax G z a else 0
  have q (a : V) : 0≤tax G z a-r a := by
    unfold r;split
    · omega
    · rw [Int.sub_zero];exact gap (w G z a)
  have t : S G.vs (fun a => tax G z a-r a)=0 := by
    unfold r;rw [sub,account H i,b,point G.vs x _ G.nodup,if_pos (G.all x)]
    unfold tax;rw [e];decide
  have h := vanish G.vs _ q t y (G.all y)
  unfold r at h;rw [if_neg (Ne.symm n),Int.sub_zero] at h
  exact (Int.mul_eq_zero.mp h).imp id (fun u => by omega)
#print axioms tail
#print axioms top
#print axioms isolated
end S598
