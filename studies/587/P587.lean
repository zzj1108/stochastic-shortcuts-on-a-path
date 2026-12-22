import P586
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S587
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
def D (G : Graph V) (z : V → Zone) := five (delta G z)
def g (z : V → Zone) (f : I → V → Int) (i : I) (x : V) := f i x-Q z x
theorem total (L : Loose G z f) : S G.vs (Q z)=2420+D G z := by
  have k := congrArg (S G.vs) (funext L.row)
  simp only [five,add,scale] at k
  have h (i : I) := (moments L i).1
  simp only [h] at k
  unfold D five;omega

theorem center (L : Loose G z f) (i : I) :
    dot G (g z f i) (g z f i)=15*delta G z i+D G z := by
  have k (x : V) : g z f i x*g z f i x=f i x*f i x-2*f i x+Q z x := by
    unfold g
    by_cases h : z x=.mixed
    · simp only [Q,ind,h,if_true,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one];omega
    · simp [L.off i x h,Q,ind,h]
  have a := moments L i
  unfold dot at *
  rw [funext k,add,sub,scale,total L]
  omega

theorem word (L : Loose G z f) (i j : I) : Word G (diff f i j) :=
  fun x => (modular L i j x).1

theorem lower (L : Loose G z f) (i j : I) (ne : i≠j)
    (h : 0<delta G z i+delta G z j) : 90≤wt G (diff f i j) := by
  apply minimum (word L i j)
  have q (x : V) : 0≤U (diff f i j) x := by unfold U;split <;> decide
  have a := pos G.vs _ q
  unfold wt
  by_cases b : S G.vs (U (diff f i j))=0
  · have c (x : V) : diff f i j x=0 := by
      have m := vanish G.vs _ q b x (G.all x)
      have y := (modular L i j x).2
      unfold U at m;split at m <;> omega
    have d := dist L i j ne
    simp only [dot,c,Int.zero_mul,fixed,Int.mul_zero] at d;omega
  · omega

theorem envelope (L : Loose G z f) (i j : I) :
    wt G (diff f i j) ≤ 15*(delta G z i+delta G z j)+2*D G z := by
  have k (x : V) :
      U (diff f i j) x≤g z f i x*g z f i x + g z f j x*g z f j x := by
    have a := sq (g z f i x)
    have b := sq (g z f j x)
    by_cases c : g z f i x*g z f i x=0 ∧ g z f j x*g z f j x=0
    · have e : diff f i j x=0 := by
        have y := Int.mul_eq_zero.mp c.1
        have u := Int.mul_eq_zero.mp c.2
        unfold g at y u;unfold diff;omega
      simp [U,e,c]
    · unfold U;split <;> omega
  have a := mono G.vs k
  rw [add] at a
  have b := center L i
  have c := center L j
  unfold dot at b c;unfold wt;omega

#print axioms total
#print axioms center
#print axioms lower
#print axioms envelope
end S587
