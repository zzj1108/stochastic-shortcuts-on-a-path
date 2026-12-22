import P594
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S595
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
open S594

def v (G : Graph V) (z : V → Zone) (x : V) := 3*w G z x-2*F z x
theorem sumB (H : Painted G z) : S G.vs (B z)=550 := by
  unfold B;simp only [five,add,(sizes H _).1];decide
theorem sumF (H : Painted G z) : S G.vs (F z)=2970 := by
  unfold F;rw [add,sumB H,(sizes H 0).2];decide
theorem sumW (H : Painted G z) : S G.vs (w G z)=1980 := by
  have k := totalA G (B z)
  have r : S G.vs (R z)=275 := by unfold R;simp only [five,add,H.rim];decide
  rw [funext (ab H)] at k
  simp only [add,scale,r,sumB H,sumF H] at k
  omega
theorem transport (H : Painted G z) (x : V) :
    A G (w G z) x=40*F z x-8*w G z x+36*R z x := by
  have k := linearWalk G (B z) x
  rw [funext (ab H),sumB H] at k
  simp only [plusA,timesA,ab H,far H,rimEq H] at k
  have t := parts z x
  omega
theorem minusEight (H : Painted G z) (x : V) :
    A G (v G z) x= -8*v G z x := by
  unfold v;rw [minusA,timesA,timesA,transport H,far H];omega
theorem line (H : Painted G z) (i : I) (x : V) (q : z x=.rim i) :
    A G (w G z) x=36 := by
  rw [transport H];unfold F;rw [evalB,evalR];simp [w,Q,ind,q]
theorem residue (G : Graph V) (z : V → Zone) (x : V) :
    (v G z x-F z x)%3=0 ∧ (F z x=0 → v G z x=0) := by
  unfold v F;rw [evalB];cases e : z x <;> simp [w,Q,ind,e] <;> omega
#print axioms sumW
#print axioms minusEight
#print axioms line
#print axioms residue
end S595
