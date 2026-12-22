import P595
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S596
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
open S594
open S595
def Y (G : Graph V) (z : V → Zone) (x : V) := 27*B z x+3*v G z x-5*F z x
theorem seven (H : Painted G z) (x : V) :
    A G (Y G z) x=7*Y G z x := by
  unfold Y;rw [minusA,plusA,timesA,timesA,timesA,minusEight H,ab H,far H]
  unfold v;omega

theorem inverse (b p y a r : V → Int)
    (hf : ∀ x, A G a x=52*a x+54*r x)
    (hp : ∀ x, A G p x= -8*p x) (hy : ∀ x, A G y x=7*y x)
    (h : ∀ x, y x=27*b x+3*p x-5*a x)
    (l : ∀ x, (p x-a x)%3=0) (x : V) :
    A G b x=7*b x+5*a x+5*((p x+2*a x)/3)+10*r x := by
  have k := hy x
  rw [funext h,minusA,plusA,timesA,timesA,timesA,hp,hf] at k
  dsimp only at k
  have := l x;omega

theorem orthogonal (G : Graph V) (p y : V → Int)
    (hp : ∀ x, A G p x= -8*p x) (hy : ∀ x, A G y x=7*y x) :
    dot G p y=0 := by
  have k := pairing G p y
  unfold dot at *
  simp only [hp,hy,Int.mul_left_comm _ 7,Int.mul_left_comm _ (-8),Int.mul_comm (y _) (p _),scale] at k
  omega

theorem decode (G : Graph V) (z : V → Zone) (x : V) :
    (Y G z x-3*v G z x+5*F z x)/27=B z x := by unfold Y;omega
#print axioms seven
#print axioms inverse
#print axioms orthogonal
#print axioms decode
end S596
