import P605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Transfer606
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)

def rate (d : Bool) (m : Int) : Int :=
  if d then if m=2 then 5 else if m=3 then 28 else 20 else 20
def flow (d : Bool) (G : Graph V) (z z' : V → Zone) (i j : I) (x : V) :=
  (2*P z i x-1)*(rate d (cell G z z' i j)*w G z z' i j x)
def weight (d : Bool) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  20*price G z z' i x+five (fun j => flow d G z z' i j x)
def cost (d : Bool) (G : Graph V) (z z' : V → Zone) (i : I) := S G.vs (weight d G z z' i)
def pull (d : Bool) (G : Graph V) (z z' : V → Zone) (i j : I) := S G.vs (flow d G z z' i j)
theorem rateRange (d : Bool) (m : Int) : 0≤rate d m ∧ rate d m≤28 := by
  unfold rate;split <;> repeat' first | split | decide
theorem interpret (d : Bool) (G : Graph V) (z z' : V → Zone) (i : I) :
    cost d G z z' i=20*fee G z z' i+five (pull d G z z' i) := by
  unfold cost weight;simp only [fee,pull,five,add,scale]
theorem statement (d : Bool) (G : Graph V) (z z' : V → Zone) :
    five (cost d G z z')=20*five (fee G z z')+five (fun i => five (pull d G z z' i)) := by
  simp only [interpret,five];omega
variable (p : Duo G z z')
include p
theorem mirror (i j : I) (x : V) : w G z z' i j x=w G z' z j i x := by
  unfold Price604.w;rw [transfer p,Int.mul_comm (P z i x)]
theorem cancel (d : Bool) (i j : I) (x : V) :
    flow d G z z' i j x+flow d G z' z j i x≤0 := by
  unfold flow
  rw [←swapCell G z z' i j,←mirror p]
  have a := Int.mul_nonneg (rateRange d (cell G z z' i j)).1 (wNN p i j x)
  rcases blk z i x with h|⟨h,_⟩ <;> rcases blk z' j x with k|⟨k,_⟩ <;> rw [h,k]
  · omega
  · omega
  · omega
  have y : w G z z' i j x=0 := by
    unfold Price604.w;rw [Unit605.common p i j x h k,h,k];decide
  rw [y,Int.mul_zero];omega
theorem pair (d : Bool) (i j : I) :
    pull d G z z' i j+pull d G z' z j i≤0 := by
  have a := mono G.vs (cancel p d i j);rw [add,fixed,Int.mul_zero] at a;exact a
theorem noGain (d : Bool) :
    five (fun i => five (pull d G z z' i))+five (fun j => five (pull d G z' z j))≤0 := by
  have a (i : I) : five (pull d G z z' i)+five (fun j => pull d G z' z j i)≤0 := by
    have y := sum5 _ _ (pair p d i);simp only [five] at y ⊢;omega
  rw [←sumSwap (pull d G z' z)]
  have t := sum5 _ _ a
  simp only [five] at t ⊢;omega
theorem combined (d : Bool) :
    five (cost d G z z')+five (cost d G z' z)≤800*(1100-M G z-M G z') := by
  have := noGain p d;have := totalPay p.H p.J;have := totalPay p.J p.H
  rw [statement,statement];omega
def layer (m : Int) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  five (fun j => if cell G z z' i j=m then w G z z' i j x else 0)
def headCount (m : Int) (v : I → Int) := five (fun j => if v j=m then (1:Int) else 0)
def core (d : Bool) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  weight d G z z' i x-(if d then 15*layer 2 G z z' i x-8*layer 3 G z z' i x else 0)
def pool (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  five (fun j => if cell G z z' i j≥3 then diffPair (r G z i x) (u G z z' i x j) else 0)
def big (v : I → Int) := five (fun j => if v j≥3 then val (v j) else 0)
theorem layerNN (m : Int) (i : I) (x : V) : 0≤layer m G z z' i x := by
  apply gap5 _ 0;intro j;dsimp only;split
  · exact wNN p i j x
  decide
theorem smallCap (i : I) (x : V) : layer 2 G z z' i x≤errorSum G z z' i x := by
  apply sum5;intro j;dsimp only;split
  · exact Int.le_refl _
  exact wNN p i j x
theorem twoMass (i : I) :
    S G.vs (layer 2 G z z' i) =40*headCount 2 (cell G z z' i) := by
  have h (j : I) : S G.vs (fun x => if cell G z z' i j=2 then w G z z' i j x else 0)=
      40*(if cell G z z' i j=2 then 1 else 0) := by
    by_cases e : cell G z z' i j=2
    · have a := Free604.forbidden p i j (by omega)
      unfold Packing603.overlap at a
      simp only [if_pos e];rw [sumW p];simp only [exc,e,a];decide
    simp only [if_neg e,fixed,Int.mul_zero]
  unfold layer;simp only [headCount,five,add,h];omega
theorem threeMass (i : I) :
    S G.vs (layer 3 G z z' i) ≤120*headCount 3 (cell G z z' i) := by
  have h (j : I) : S G.vs (fun x => if cell G z z' i j=3 then w G z z' i j x else 0)≤
      120*(if cell G z z' i j=3 then 1 else 0) := by
    by_cases e : cell G z z' i j=3
    · have t := Packing603.overlapNN G z z' i j;unfold Packing603.overlap at t
      simp only [if_pos e];rw [sumW p];simp only [exc,e];omega
    simp only [if_neg e,fixed,Int.mul_zero,Int.le_refl]
  have a := sum5 _ _ h;unfold layer;simp only [headCount,five,add] at a ⊢;omega
theorem poolTotal (i : I) :
    S G.vs (pool G z z' i)=20*big (cell G z z' i) := by
  have h (j : I) : S G.vs (fun x => if cell G z z' i j≥3 then diffPair (r G z i x) (u G z z' i x j) else 0)=
      20*(if cell G z z' i j≥3 then val (cell G z z' i j) else 0) := by
    by_cases e : cell G z z' i j≥3
    · simp only [if_pos e,pairTotal p,val]
    simp only [if_neg e,fixed,Int.mul_zero]
  unfold pool;simp only [big,five,add,h];omega


theorem narrow (i j : I) (h : cell G z z' i j≤1) (x : V) :
    w G z z' i j x=0 := by
  have b := Packing603.widthCap (Free604.stablePart p i j) _ (totalPart p i j) x
  change 3*u G z z' i x j≤_ at b
  have y := (summary p i x).2 j
  have a : fac (u G z z' i x j)=0 := by
    have g : u G z z' i x j=0 ∨ u G z z' i x j=1 := by omega
    rcases g with t|t <;> rw [t] <;> decide
  have n := wNN p i j x
  unfold Price604.w at n ⊢;rw [a] at n ⊢
  rcases blk z i x with e|⟨e,_⟩ <;> rcases blk z' j x with f|⟨f,_⟩ <;> rw [e,f] at n ⊢ <;> omega
theorem small (i : I) (m : ∀ j, cell G z z' i j≤3) (x : V) :
    layer 2 G z z' i x+layer 3 G z z' i x=errorSum G z z' i x := by
  have b (j : I) : (if cell G z z' i j=2 then w G z z' i j x else 0)+
      (if cell G z z' i j=3 then w G z z' i j x else 0)=w G z z' i j x := by
    have a := m j
    by_cases t : cell G z z' i j≤1
    · rw [narrow p i j t];simp
    split <;> split <;> omega
  have := b 0;have := b 1;have := b 2;have := b 3;have := b 4
  simp only [layer,errorSum,five];omega


omit p in
theorem book (d : Bool) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :
    let s := if d then 15*layer 2 G z z' i x-8*layer 3 G z z' i x else 0
    weight d G z z' i x=20*price G z z' i x+(2*P z i x-1)*(20*errorSum G z z' i x-s) := by
  dsimp only
  have l (j : I) : rate d (cell G z z' i j)*w G z z' i j x=
      20*w G z z' i j x-(if d then 15*(if cell G z z' i j=2 then w G z z' i j x else 0)-
        8*(if cell G z z' i j=3 then w G z z' i j x else 0) else 0) := by
    cases d <;> simp only [rate] <;> repeat' first | split | omega
  unfold weight flow
  simp only [l,five,←Int.mul_add]
  congr 2
  cases d <;> simp [errorSum,layer,five] <;> omega
theorem mixed (d : Bool) (i : I) (x : V) (a : z x≠.block i) :
    core d G z z' i x=20*sep G z z' i x := by
  have b := (Charges605.ordinary p i x a).1
  unfold core;rw [book,show P z i x=0 from if_neg a];omega
theorem monoRow (d : Bool) (i : I) (x : V) (a : z x=.block i) :
    core d G z z' i x=40*errorSum G z z' i x-
      (if d then 30*layer 2 G z z' i x-16*layer 3 G z z' i x else 0) := by
  have b := (oldBlock p i x a).2
  unfold core;rw [book,show P z i x=1 from if_pos a];cases d <;> simp <;> omega
omit p in
theorem fullPrice (i : I) (x : V) :
    weight false G z z' i x=core false G z z' i x := by simp [core]
theorem lowerCore (i : I) (x : V) (a : z x=.block i) :
    40*errorSum G z z' i x-30*layer 2 G z z' i x≤core true G z z' i x := by
  rw [monoRow p true i x a];have := layerNN p 3 i x;simp;omega
theorem mass (i : I) :
    S G.vs (core true G z z' i)+600*headCount 2 (cell G z z' i)-960*headCount 3 (cell G z z' i)≤
      cost true G z z' i := by
  have k := threeMass p i
  unfold cost core
  simp only [↓reduceIte,sub,scale,twoMass p];omega
theorem poolBound (i : I) (x : V) : pool G z z' i x≤sep G z z' i x := by
  rw [←Charges605.whole p];apply sum5;intro j;dsimp only;split
  · exact Int.le_refl _
  exact Charges605.crossed p i j x
theorem sepNN (i : I) (x : V) : 0≤sep G z z' i x := by
  rw [←Charges605.whole p];apply gap5 _ 0;exact fun j => Charges605.crossed p i j x
theorem half (i j : I) (x : V) :
    2*diffPair (r G z i x) (u G z z' i x j)≤sep G z z' i x := by
  obtain ⟨a,b⟩ := summary p i x;exact splitFac _ b _ a j
theorem one (i : I) (x : V) (k : bulk (cell G z z' i)=1) :
    2*pool G z z' i x≤sep G z z' i x := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  have s := rowSum p i
  have a : 3≤cell G z z' i j := by have := sum5 _ _ t;simp only [five] at this s;omega
  let v := fun j => if cell G z z' i j≥3 then diffPair (r G z i x) (u G z z' i x j) else 0
  have y (l : I) (d : l≠j) : v l=0 := if_neg (by have := Quarter605.oneHeavy _ k j a l d;omega)
  change 2*five v≤_
  rw [single v j y];unfold v;rw [if_pos a];exact half p i j x
theorem priced (i : I) (x : V) (q : z x=.block i) :
    5*pool G z z' i x-bulk (cell G z z' i)*sep G z z' i x≤
      (5+bulk (cell G z z' i))*errorSum G z z' i x-5*layer 2 G z z' i x := by
  have h : Charges605.face G z z' i x=fun j =>
      (if cell G z z' i j≥3 then diffPair (r G z i x) (u G z z' i x j) else 0)+
      (if cell G z z' i j=2 then w G z z' i j x else 0) := by
    funext j;unfold Charges605.face;split
    · next e => rw [if_neg (show cell G z z' i j≠2 by omega),Int.add_zero]
    next e =>
      by_cases t : cell G z z' i j=2
      · rw [if_pos t,Int.zero_add]
      rw [if_neg t,Int.add_zero];exact narrow p i j (by omega) x
  have w : five (Charges605.face G z z' i x)=pool G z z' i x+layer 2 G z z' i x := by
    rw [h];simp only [five,pool,layer];omega
  have f := (Charges605.special p i x q).2
  have d := (oldBlock p i x q).2
  have s := sepNN p i x;have g := penalty p i x
  rw [Int.add_mul]
  rcases bBit z' x with o|o
  · have m := Charges605.divers p i x q o
    have b := congrArg (fun t : Int => bulk (cell G z z' i)*t) (show sep G z z' i x+errorSum G z z' i x=20 by omega)
    dsimp only at b;rw [Int.mul_add,Int.mul_comm _ 20] at b;omega
  have j := poolBound p i x
  rw [show sep G z z' i x=0 by omega,show errorSum G z z' i x=0 by omega,Int.mul_zero]
  have := smallCap p i x;omega


#print axioms rateRange
#print axioms interpret
#print axioms statement
#print axioms mirror
#print axioms cancel
#print axioms pair
#print axioms noGain
#print axioms combined
#print axioms layerNN
#print axioms smallCap
#print axioms twoMass
#print axioms threeMass
#print axioms poolTotal
#print axioms narrow
#print axioms small
#print axioms book
#print axioms mixed
#print axioms monoRow
#print axioms fullPrice
#print axioms lowerCore
#print axioms mass
#print axioms poolBound
#print axioms sepNN
#print axioms half
#print axioms one
#print axioms priced
end Transfer606
