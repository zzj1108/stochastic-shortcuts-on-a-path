import P588
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S589
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S587 Strength
open S583 S588
theorem row (a b t q : Int) (ha : 0≤a ∧ a≤4) (hb : 0≤b ∧ b≤4)
    (ht : 0≤t ∧ t≤1) (hq : q=0 ∨ q=1) (w : a+b+3*t=5*q) :
    let r := fun _ : Unit => a-t
    (a-t)*(a-t)+(b-t)*(b-t)=2*U r ()+15*(q-t)-4*H r () ∧ H r () ≤ q-t := by
  have y : b=5*q-3*t-a := by omega
  have m : t=0 ∨ t=1 := by omega
  rw [y] at hb ⊢
  rcases split4 ha with x|x|x|x|x <;> rcases m with e|e <;> rcases hq with z|z <;>
    subst a <;> subst t <;> subst q <;> first | decide | omega

theorem exactTwo (L : Loose G z f) (i j k : I) (q : delta G z i=0)
    (u : 0<delta G z j) (v : 0<delta G z k) (ne : j≠k)
    (free : ∀ x, x≠j → x≠k → delta G z x=0) :
    wt G (diff f j i)=5*D G z+2*mass G (diff f j i) ∧ mass G (diff f j i)≤D G z := by
  have b (x : V) : f j x + f k x + 3*f i x = 5*Q z x := by
    have e := deleteTwo (fun l=>f l x) j k (f i x) ne
      (fun l y w => agree L l i (free l y w) q x)
    exact e.symm.trans (L.row x)
  have t : D G z=delta G z j+delta G z k+3*0 := deleteTwo (delta G z) j k 0 ne free
  have d := dist L j i (by intro h;rw [h] at u;omega)
  have a := dist L k i (by intro h;rw [h] at v;omega)
  have c (x : V) :
      diff f j i x*diff f j i x+diff f k i x*diff f k i x=
        2*U (diff f j i) x+15*(Q z x-f i x)-4*H (diff f j i) x ∧ H (diff f j i) x≤Q z x-f i x :=
    row _ _ _ _ (L.range j x) (L.range k x) ⟨(L.range i x).1,full L i q x⟩
      (by unfold Q ind;split <;> simp) (b x)
  have m := congrArg (S G.vs) (funext (fun x => (c x).1))
  have n := mono G.vs (fun x => (c x).2)
  simp only [add,sub,scale,total L,(moments L i).1] at m n
  unfold dot at d a;unfold wt mass;omega

#print axioms row
#print axioms exactTwo
end S589
