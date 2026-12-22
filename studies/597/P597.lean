import P596
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S597
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
open S594
open S595 S596
def tax (G : Graph V) (z : V → Zone) (x : V) := w G z x*(w G z x-1)
theorem account (H : Painted G z) (i : I) :
    S G.vs (tax G z)=440-15*E G z i := by
  have k (x : V) : D G z i x=tax G z x := by
    cases h : z x with
    | core => rw [costCore H i x h];simp [tax,w,h]
    | rim j => rw [costRim H i j x h];simp [tax,w,h]
    | block j => rw [costBlock H i j x h];simp [tax,w,h]
    | mixed => rw [costMixed H i x h];simp [tax,w,h,Int.sub_sub]
  rw [← funext k,balance H]
theorem normV (H : Painted G z) (i : I) :
    dot G (v G z) (v G z)=9900-135*E G z i := by
  have a (x : V) : v G z x*v G z x=9*tax G z x-3*w G z x+4*F z x := by
    have t : F z x=0 ∨ F z x=1 := by
      unfold F;rw [evalB];cases h : z x <;> simp [Q,ind,h]
    rcases t with h|h
    · have b := (residue G z x).2 h
      have c : w G z x=0 := by unfold v at b;omega
      simp [b,h,tax,c]
    · unfold v tax;rw [h]
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.mul_left_comm (w G z x) 3,
        Int.mul_comm (w G z x) 2];omega
  unfold dot
  rw [funext a,add,sub,scale,scale,scale,account H i,sumW H,sumF H];omega

theorem splitNorm (H : Painted G z) :
    dot G (Y G z) (Y G z)+9*dot G (v G z) (v G z)=326700 := by
  have q (x : V) : (27*B z x-5*F z x)*(27*B z x-5*F z x)=459*B z x+25*F z x := by
    unfold F;rw [evalB];cases h : z x <;> simp [Q,ind,h] <;> decide
  have a (x : V) : Y G z x*Y G z x+9*(v G z x*v G z x)-6*(v G z x*Y G z x)
      =459*B z x+25*F z x := by
    have k : 27*B z x-5*F z x=Y G z x-3*v G z x := by unfold Y;omega
    rw [← q,k]
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm _ 3,
      Int.mul_comm (Y G z x) (v G z x)];omega
  have b := congrArg (S G.vs) (funext a)
  have c := orthogonal G _ _ (minusEight H) (seven H)
  unfold dot at *
  simp only [add,sub,scale,sumB H,sumF H] at b;omega
theorem normY (H : Painted G z) (i : I) :
    dot G (Y G z) (Y G z)=237600+1215*E G z i := by
  have := splitNorm H;have := normV H i;omega
#print axioms account
#print axioms normV
#print axioms splitNorm
#print axioms normY
end S597
