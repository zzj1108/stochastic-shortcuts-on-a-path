import Budget609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Defect609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609
def debt (G : Graph V) (z : V → Zone) (i : I) (y : V) :=
  10*W z i y-W z i y*A G (P z i) y
def extra (G : Graph V) (z : V → Zone) (i : I) (t : V) :=
  max 0 (r G z i t-F z t-4*P z i t)
variable (H : LocalData G z) (i : I)
theorem extraNN (G : Graph V) (z : V → Zone) (i : I) (t : V) :
    0≤extra G z i t := Int.le_max_left _ _
include H
theorem totalDebt : S G.vs (debt G z i)=5*delta G z i := by
  have b (x : V) : P z i x*A G (W z i) x=5*P z i x := by
    by_cases k : z x=.block i
    · rw [H.mono x i k,Int.mul_comm]
    simp [P,ind,k]
  have e := pairing G (W z i) (P z i)
  unfold dot at e;rw [show (fun x => P z i x*A G (W z i) x)=_ from funext b,scale] at e
  unfold debt delta;rw [sub,scale,e,perColor H];omega
theorem load (y : V) (w : W z i y=1) : A G (r G z i) y=94 ∧ A G (F z) y=54 := by
  have a := stableColor H i
  obtain ⟨m,u,v⟩ := valency H a
  rw [perColor H] at u
  have l := a.2.1 y;have := rBit z y
  have q : R z y=1 := by omega
  have t := rimFar H a m (by rw [perColor H];exact u) v y q
  have c : C z y=0 ∨ C z y=1 := indBit z .core y
  have := fBit z y;have := parts z y
  rw [farRule H];unfold r;omega
theorem extraAt (y t : V) (w : W z i y=1) (k : G.a y t=1) :
    extra G z i t=r G z i t-F z t-4*P z i t := by
  have a : 1≤A G (W z i) t := by
    have p (x : V) : 0≤G.a t x*W z i x := by
      rcases G.bit t x with e|e <;> rw [e] <;> have := (stableColor H i).1 x <;> omega
    have := Packing603.memberBound G _ p y
    rw [G.sym t y,k,w] at this;exact this
  apply Int.max_eq_right
  rcases blk z i t with h|⟨h,_⟩
  · unfold r freq;rw [h];rcases fBit z t with e|e <;> rw [e] <;> omega
  have := (Unit605.blockCount (show Duo G z z from ⟨H,H,rfl⟩) i t h).1
  have := fBit z t;omega
theorem valence (y : V) (w : W z i y=1) :
    A G (extra G z i) y=4*debt G z i y := by
  have h (t : V) : G.a y t*extra G z i t=G.a y t*(r G z i t-F z t-4*P z i t) := by
    rcases G.bit y t with e|e
    · rw [e,Int.zero_mul,Int.zero_mul]
    rw [extraAt H i y t w e]
  have b : A G (extra G z i) y=A G (fun t => r G z i t-F z t-4*P z i t) y :=
    congrArg (S G.vs) (funext h)
  rw [b,minusA,minusA,timesA,(load H i y w).1,(load H i y w).2]
  unfold debt;rw [w];omega
theorem debtNN (y : V) : 0≤debt G z i y := by
  rcases (stableColor H i).1 y with h|h
  · simp [debt,h]
  have e := nnA G _ (extraNN G z i) y;rw [valence H i y h] at e;omega
theorem inc (y t : V) (k : G.a y t=1) :
    debt G z i y+extra G z i t≤A G (debt G z i) t := by
  have h (x : V) :
      (if y=x then debt G z i x else 0)+
      (if y=x ∨ extra G z i t=0 then 0 else G.a t x*W z i x)≤G.a t x*debt G z i x := by
    by_cases e : y=x
    · subst x;rw [if_pos rfl,if_pos (Or.inl rfl),G.sym t y,k];omega
    rw [if_neg e]
    have := debtNN H i x
    rcases G.bit t x with m|m
    · rw [m];split <;> omega
    rw [m];split
    · omega
    next q =>
      rcases (stableColor H i).1 x with u|u
      · omega
      have f : debt G z i x≠0 := by
        intro l
        have r := valence H i x u;rw [l,Int.mul_zero] at r
        exact q (Or.inr (localZero G _ x t (extraNN G z i) r ((G.sym x t).trans m)))
      omega
  have v := mono G.vs h
  rw [add,point _ _ _ G.nodup,if_pos (G.all y)] at v
  apply Int.le_trans _ v
  by_cases n : extra G z i t=0
  · simp [n,fixed]
  have b : extra G z i t≤A G (W z i) t-1 := by
    have := blk z i t
    unfold extra r freq at n ⊢
    rcases fBit z t with a|a <;> rw [a] at n ⊢ <;> simp only [Int.zero_mul,Int.one_mul] at n ⊢ <;> omega
  have eq (x : V) :
      (if y=x ∨ extra G z i t=0 then 0 else G.a t x*W z i x)=
      G.a t x*W z i x-(if y=x then G.a t x*W z i x else 0) := by
    by_cases e : y=x <;> simp [e,n]
  rw [funext eq,sub,point _ _ _ G.nodup,if_pos (G.all y),G.sym t y,k]
  have := (stableColor H i).1 y;unfold A at b;omega

def surplus (G : Graph V) (z : V → Zone) (i : I) (y t : V) :=
  A G (debt G z i) t-debt G z i y-extra G z i t
theorem tight (y : V) (w : W z i y=1) :
    0≤A G (surplus G z i y) y ∧
    A G (surplus G z i y) y+A G (debt G z i) y+5*debt G z i y=5*delta G z i := by
  constructor
  · apply pos;intro t;unfold surplus
    rcases G.bit y t with k|k
    · rw [k];omega
    rw [k];have := inc H i y t k;omega
  have b := linearWalk G (debt G z i) y
  have u : A G (fun _ => debt G z i y) y=57*debt G z i y := by
    simp only [A,Int.mul_comm _ (debt G z i y),scale,G.deg,Int.mul_comm]
  unfold surplus
  rw [minusA,minusA,u,valence H i y w]
  rw [totalDebt H] at b;omega
theorem support (s : delta G z i=1) : Bit (debt G z i) ∧ S G.vs (debt G z i)=5 := by
  refine ⟨?_,by rw [totalDebt H,s];decide⟩
  intro y
  rcases (stableColor H i).1 y with w|w
  · simp [debt,w]
  have := debtNN H i y;have := nnA G _ (debtNN H i) y;have := tight H i y w;omega
theorem neighbors (s : delta G z i=1) (y : V) (p : debt G z i y=1) :
    A G (debt G z i) y=0 ∧ ∀ t, G.a y t=1 →
    A G (debt G z i) t=1+extra G z i t := by
  have w : W z i y=1 := by
    rcases (stableColor H i).1 y with e|e
    · simp [debt,e] at p
    exact e
  have h := tight H i y w;have := nnA G _ (debtNN H i) y
  refine ⟨by omega,?_⟩
  intro t k
  have posn (x : V) : 0≤G.a y x*surplus G z i y x := by
    rcases G.bit y x with a|a
    · simp [a]
    have := inc H i y x a;unfold surplus;rw [a];omega
  have u := vanish G.vs _ posn (show A G (surplus G z i y) y=0 by omega) t (G.all t)
  rw [k] at u;unfold surplus at u;omega

-- print checks
#print axioms extraNN
#print axioms totalDebt
#print axioms load
#print axioms extraAt
#print axioms valence
#print axioms debtNN
#print axioms inc
#print axioms tight
#print axioms support
#print axioms neighbors
end Defect609
