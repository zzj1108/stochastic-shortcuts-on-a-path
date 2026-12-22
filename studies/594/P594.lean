import P593
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S594
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}

def F (z : V → Zone) (x : V) := B z x+Q z x
def w (G : Graph V) (z : V → Zone) (x : V) : Int :=
  match z x with
  | .block j => A G (P z j) x
  | .mixed => A G (P z 0) x-1
  | _ => 0
omit [DecidableEq V] in
theorem parts (z : V → Zone) (x : V) : C z x + R z x + F z x=1 := by
  unfold F;rw [evalB,evalR];cases h : z x <;> simp [Q,C,ind,h]
theorem far (H : Painted G z) (x : V) : A G (F z) x=52*F z x+54*R z x := by
  have t : F z=fun y => 1-C z y-R z y := by funext y;have := parts z y;omega
  have u : A G (fun _ => 1) x=57 := by simp [A,G.deg]
  have := parts z x
  conv => lhs;rw [t,minusA,minusA,u,coreEq H,rimEq H]
  omega
theorem ab (H : Painted G z) (x : V) :
    A G (B z) x=7*B z x+5*F z x+5*w G z x+10*R z x := by
  have k : A G (B z) x=five (fun i => A G (P z i) x) := by
    simp only [A,B,five,Int.mul_add,add]
  rw [k,show F z x=B z x+Q z x from rfl,evalB,evalR]
  cases h : z x with
  | core => simp [five,coreZero H _ x h,w,h,Q,ind]
  | rim i =>
    have q : five (fun j : I => if i=j then (10:Int) else 0)=10 := by clear h;revert i;decide
    simp only [profile H i _ x h,q]
    simp [Q,w,ind,h]
  | block i => rw [count H i x h];simp [Q,w,ind,h];omega
  | mixed => rw [mixCount H x h];simp [Q,w,ind,h];omega
theorem blockWord (H : Painted G z) : Code.Word G (B z) := by
  intro x;rw [ab H];omega
theorem recoverB (H : Painted G z) (x : V) :
    (A G (B z) x%5=2 ↔ B z x=1) := by
  rw [ab H,evalB]
  cases z x <;> dsimp only <;> omega
#print axioms far
#print axioms ab
#print axioms blockWord
#print axioms recoverB
end S594
