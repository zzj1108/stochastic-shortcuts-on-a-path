import CellSum
import RankGeometry
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Shortcuts.Cell
variable {n : Nat}

def g (l r j : Int) (odd : Bool) : Int :=
  if odd then 6*(l*r*(2*j)+(l+r)*(j*(j+1)))+2*j*(j+1)*(j+2)
  else 6*(l*r*(2*j-1)+(l+r)*(j*j))+j*(j+1)*(2*j+1)

private theorem scaled (a b : Fin n) (t : Nat) (o : Bool) (ht : 1≤t)
    (hk : b.val=a.val+2*t+(if o then 1 else 0)) :
    6*(chordGain (a,b):Int)=g a.val (n-1-b.val : Nat) t o := by
  change 6*(singleGain a b:Int)=_
  rw [singleGain_formula a b (by change a.val≤b.val;omega)]
  cases o with
  | false =>
    have s := congrArg (fun x : Nat => (x:Int)) (inner_even t)
    rw [show b.val-a.val=2*t by simp at hk;omega,wings_even]
    simp only [Int.natCast_add,Int.natCast_mul,show ((2*t-1:Nat):Int)=2*(t:Int)-1 by omega,
      g,Bool.false_eq_true,↓reduceIte] at *
    intPoly
  | true =>
    have s := congrArg (fun x : Nat => (x:Int)) (inner_odd t)
    rw [show b.val-a.val=2*t+1 by simp at hk;omega,wings_odd]
    simp only [Nat.add_sub_cancel,g,↓reduceIte] at *
    intPoly

private theorem ab (l m : Int) :
    4*(g l l m true - g l (l+1) m false) =
      3*(-Pell.norm (2*m-1) (2*l+1)-1) ∧
    4*(g (l+1) (l+1) (m-1) true - g l (l+1) m false) =
      3*(Pell.norm (2*m-1) (2*l+3)+1) := by
  simp only [g,Bool.false_eq_true,↓reduceIte,Pell.norm]
  constructor <;> intPoly

private theorem cd (l m : Int) :
    4*(g (l+1) (l+1) (m-1) false - g l (l+1) (m-1) true) =
      3*(Pell.norm (2*m-1) (2*l+2)-1) ∧
    4*(g l l m false - g l (l+1) (m-1) true) =
      3*(1-Pell.norm (2*m-3) (2*l+2)) := by
  simp only [g,Bool.false_eq_true,↓reduceIte,Pell.norm]
  constructor <;> intPoly

theorem even_norms (a b c d : Fin n) (m : Nat) (hm : 2≤m)
    (hb : b.val=a.val+2*m+1) (hn : n=a.val+b.val+1)
    (hc : c.val=a.val+1) (hd : d.val=b.val-1) :
    let l := (a.val:Int)
    let z := 2*(m:Int)-1
    8*((chordGain (a,b):Int)-chordGain (a,d)) = -Pell.norm z (2*l+1)-1 ∧
    8*((chordGain (c,d):Int)-chordGain (a,d)) = Pell.norm z (2*l+3)+1 ∧
    chordGain (a,d)=chordGain (c,b) := by
  have go := scaled a b m true (by omega) hb
  have gi := scaled c d (m-1) true (by omega) (by simp;omega)
  have gu := scaled a d m false (by omega) (by simp;omega)
  have gv := scaled c b m false (by omega) (by simp;omega)
  simp only [show n-1-b.val=a.val by omega,show n-1-d.val=a.val+1 by omega,hc,
    Int.natCast_add,Int.natCast_one,show ((m-1:Nat):Int)=(m:Int)-1 by omega] at go gi gu gv
  have h := ab a.val m
  have eq : g (a.val+1) a.val m false=g a.val (a.val+1) m false := by
    simp only [g,Bool.false_eq_true,↓reduceIte];intPoly
  rw [eq] at gv
  dsimp only
  omega

theorem odd_norms (a b c d : Fin n) (m : Nat) (hm : 2≤m)
    (hb : b.val=a.val+2*m) (hn : n=a.val+b.val+1)
    (hc : c.val=a.val+1) (hd : d.val=b.val-1) :
    let w := 2*(a.val:Int)+2
    8*((chordGain (c,d):Int)-chordGain (a,d)) = Pell.norm (2*m-1) w-1 ∧
    8*((chordGain (a,b):Int)-chordGain (a,d)) = 1-Pell.norm (2*m-3) w ∧
    chordGain (a,d)=chordGain (c,b) := by
  have go := scaled a b m false (by omega) (by simp;omega)
  have gi := scaled c d (m-1) false (by omega) (by simp;omega)
  have gu := scaled a d (m-1) true (by omega) (by simp;omega)
  have gv := scaled c b (m-1) true (by omega) (by simp;omega)
  simp only [show n-1-b.val=a.val by omega,show n-1-d.val=a.val+1 by omega,hc,
    Int.natCast_add,Int.natCast_one,show ((m-1:Nat):Int)=(m:Int)-1 by omega] at go gi gu gv
  have h := cd a.val m
  have eq : g (a.val+1) a.val (m-1) true=g a.val (a.val+1) (m-1) true := by
    simp only [g,↓reduceIte];intPoly
  rw [eq] at gv
  dsimp only
  omega

#print axioms even_norms
#print axioms odd_norms
end Shortcuts.Cell
