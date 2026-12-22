import Sharp605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Quarter605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

open Charges605 Column602 Unit605 Range605
def item (G : Graph V) (z z' : V → Zone) (i : I) (x : V) := 4*price G z z' i x-rep G z i x
def total (G : Graph V) (z z' : V → Zone) (i : I) := S G.vs (item G z z' i)
theorem triple (G : Graph V) (z z' : V → Zone) (i : I) :
    3*fee G z z' i≤total G z z' i := by
  have a := mono G.vs (dominated G z z' i)
  unfold fee total item;rw [sub,scale];omega
theorem ledger (H : LocalData G z) (J : LocalData G z') :
    five (total G z z') ≤60*(550-M G z)+80*(550-M G z') := by
  have b (i : I) : total G z z' i=4*fee G z z' i-20*delta G z i := by
    unfold total item fee;rw [sub,scale,show S G.vs (rep G z i)=20*delta G z i from repeats (build H) i]
  have t := totalPay H J;simp only [five,b,delta,M] at t ⊢;omega
theorem scalar (t : Int) (q : 0≤t ∧ t≤5) :
    10*diffPair 5 t≤40+10*fac t ∧ 21*diffPair 5 t≤120+3*fac (5-t) := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases h with u|u|u|u|u|u <;> subst t <;> decide
variable (p : Duo G z z')
include p
theorem specialQ (i : I) (x : V) (q : z x=.block i) :
    item G z z' i x=4*price G z z' i x ∧
    sep G z z' i x+price G z z' i x=20-20*B z' x := by
  have t := special p i x q;unfold bill at t;unfold item;omega
theorem ordinaryQ (i : I) (x : V) (q : z x≠.block i) :
    sep G z z' i x+errorSum G z z' i x=price G z z' i x ∧
    item G z z' i x=3*price G z z' i x := by
  have t := ordinary p i x q;unfold bill at t;unfold item;omega
theorem envelope (i : I) (x : V) (m : 2≤bulk (cell G z z' i)) :
    let k := bulk (cell G z z' i)
    20*five (face G z z' i x)≤4*k*sep G z z' i x+(5+k)*item G z z' i x := by
  dsimp only
  let k := bulk (cell G z z' i)
  let c := sep G z z' i x
  let l := price G z z' i x
  let t := five (face G z z' i x)
  have s : 0≤c := by rw [show c=sep G z z' i x from rfl,←whole p];exact Column602.gap5 _ 0 (fun j => crossed p i j x)
  have d : 0≤l := payNN _ _ _ _ _
  have f : t≤c+errorSum G z z' i x := looseFace p i x
  have posk : 2≤k := m
  change 20*t≤4*k*c+(5+k)*item G z z' i x
  by_cases q : z x=.block i
  · have a : item G z z' i x=4*l ∧ c+l=20-20*B z' x := specialQ p i x q
    have e : errorSum G z z' i x=l := (oldBlock p i x q).2
    rw [a.1,Int.add_mul,Int.mul_left_comm k 4,Int.mul_assoc 4 k c]
    have y := congrArg (fun h : Int => k*h) a.2
    simp only [Int.mul_add,Int.mul_sub] at y
    rcases bBit z' x with b|b
    · have j : t≤l+4*k := divers p i x q b
      rw [b,Int.mul_zero] at y;omega
    rw [b,Int.mul_one] at y;omega
  have a : c+errorSum G z z' i x=l ∧ item G z z' i x=3*l := ordinaryQ p i x q
  have b := Int.mul_nonneg (show 0≤k-2 by omega) d
  have w := Int.mul_nonneg (show 0≤k by omega) s
  rw [Int.sub_mul] at b
  rw [a.2,Int.add_mul,Int.mul_left_comm k 3,Int.mul_assoc 4 k c]
  omega
theorem composite (i : I) (m : 2≤bulk (cell G z z' i)) :
    let k := bulk (cell G z z' i)
    400*target (cell G z z' i)≤80*k*spread G z z' i+(5+k)*total G z z' i := by
  have a := mono G.vs (fun x => envelope p i x m)
  rw [scale,add,scale,scale,sepTotal p] at a
  have b := collected p i
  dsimp only;unfold total
  rw [Int.mul_assoc 80]
  rw [Int.mul_assoc 4,Int.mul_left_comm (bulk _) 20] at a;omega



theorem refined (i j : I) (x : V) :
    let t := u G z z' i x j;let rr := r G z i x;let v := diffPair rr t
    let l := item G z z' i x;let c := sep G z z' i x
    20*v≤6*c+l+l/2 ∧ 42*v≤12*c+3*l+6*fac (rr-t) ∧
    10*v+9*(errorSum G z z' i x-w G z z' i j x)≤2*c+3*l := by
  dsimp only
  obtain ⟨a,b⟩ := summary p i x
  have t : 2*diffPair (r G z i x) (u G z z' i x j)≤sep G z z' i x := splitFac _ b _ a j
  have n := posFac (r G z i x-u G z z' i x j)
  have e := wNN p i j x;have y := penalty p i x;have f := cellPayment p i j x
  have g := crossed p i j x
  by_cases q : z x=.block i
  · have s := specialQ p i x q
    obtain ⟨z5,y5⟩ := oldBlock p i x q
    have k := FromRim.bounds _ b j
    have h := (prices p i j x).1
    rcases bBit z' x with o|o
    · have m := scalar (u G z z' i x j) ⟨b j,by omega⟩
      have d : P z' j x=0 := by rcases blk z' j x with m|⟨_,u⟩ <;> omega
      have v : w G z z' i j x=fac (u G z z' i x j) := by simp [Price604.w,d]
      rw [z5] at t n h g ⊢;omega
    omega
  have := ordinaryQ p i x q;omega


theorem inequalities (i j : I) :
    let m := cell G z z' i j;let t := total G z z' i;let s := spread G z z' i
    800*val m≤240*s+3*t ∧
    840*val m≤240*s+3*t+120*fac (11-m) ∧
    200*val m+180*(charge G z z' i-exc G z z' i j)≤40*s+3*t := by
  have y : S G.vs (fun x => fac (r G z i x-u G z z' i x j))=20*fac (11-cell G z z' i j) := by
    have c := compFactor p i j
    simp only [r,u,fac,Int.mul_sub,Int.mul_one] at c ⊢;omega
  have a := mono G.vs (fun x => (refined p i j x).2.1)
  have b := mono G.vs (fun x => (refined p i j x).2.2)
  have d (x : V) : 40*diffPair (r G z i x) (u G z z' i x j) ≤
      12*sep G z z' i x+3*item G z z' i x := by have := (refined p i j x).1;omega
  have c := mono G.vs d
  rw [scale,add,add,scale,scale,scale,pairTotal p,sepTotal p,y] at a
  rw [add,scale,scale,sub,add,scale,scale,pairTotal p,sepTotal p,sumError p,sumW p] at b
  rw [scale,add,scale,scale,pairTotal p,sepTotal p] at c
  dsimp only;unfold val total;omega
omit p in
theorem oneHeavy (v : I → Int) (s : bulk v=1) (j : I) (b : 3≤v j) (l : I) (e : l≠j) :
    v l≤2 := by
  apply Classical.byContradiction;intro x
  have t (y : I) : (if y=j then 1 else 0)+(if y=l then 1 else 0)≤hit (v y) := by
    by_cases f : y=j
    · rw [f,if_pos rfl,if_neg (Ne.symm e)];unfold hit;split <;> omega
    by_cases d : y=l
    · rw [d,if_neg e,if_pos rfl];unfold hit;split <;> omega
    rw [if_neg f,if_neg d];unfold hit;split <;> decide
  have := sum5 _ _ t;have := unit5 j 1;have := unit5 l 1
  simp only [five,bulk] at *;omega
theorem solitary (i j : I) (b : 3≤cell G z z' i j) (s : bulk (cell G z z' i)=1) :
    2*(12-Split601.size (cell G z z' i)-cell G z z' i j)≤charge G z z' i-exc G z z' i j := by
  let y := 2*cell G z z' i j-2-exc G z z' i j
  have k (a : I) : 2*cell G z z' i a-2*nz (cell G z z' i a)-(if a=j then y else 0)≤exc G z z' i a := by
    by_cases u : a=j
    · rw [u,if_pos rfl];unfold y nz;split <;> omega
    rw [if_neg u]
    have := oneHeavy _ s j b a u;have := excNN p i a
    by_cases m : cell G z z' i a=2
    · have := smallCell p i a (Or.inl m);unfold nz;split <;> omega
    unfold nz;split <;> omega
  have := sum5 _ _ k;have := unit5 j y;have := rowSum p i
  simp only [y,charge,Split601.size,five] at *;omega
omit p in
theorem arith (n m s l : Int) (a : 2≤n ∧ n≤5) (b : 5≤m ∧ m≤9)
    (h : 11≤n*m) (u : s≤60+6*n+val m-6*m) (d : s≤110-m*(m-1))
    (w : 800*val m≤240*s+3*l) (v : 840*val m≤240*s+3*l+120*fac (11-m)) :
    4000≤n*l ∧ (n≤3 → 1400≤l) := by
  have r : m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  have e : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  unfold val fac at *
  rcases r with y|y|y|y|y <;> subst m <;> rcases e with q|q|q|q <;> subst n <;> omega
omit p in
theorem compactArith (n m k e s l : Int) (a : 2≤n ∧ n≤5) (b : 3≤m ∧ m≤4)
    (u : 0≤e ∧ e≤k ∧ k≤n ∧ n+2*k+e≤11 ∧ 11≤2*n+k+e) (v : s=88+2*n-2*k-4*e)
    (y : k=1 → 200*val m+360*(12-n-m)≤40*s+3*l)
    (w : 2≤k → 400*(22-2*n+20*k+2*e)≤80*k*s+(5+k)*l) :
    4000≤n*l ∧ (n≤3 → 1400≤l) := by
  have := ranges n k e a u
  have r : k=1 ∨ k=2 ∨ k=3 := by omega
  have g : n=3 ∨ n=4 ∨ n=5 := by omega
  have t : m=3 ∨ m=4 := by omega
  unfold val at *
  rcases r with h|h|h <;> subst k <;> rcases g with f|f|f <;> subst n <;> rcases t with z|z <;> subst m <;> omega
theorem mainRow (i : I) (q : Split (cell G z z' i)) (y : ∀ j, cell G z z' i j≤9) :
    let n := Split601.size (cell G z z' i)
    4000≤n*total G z z' i ∧ (n≤3 → 1400≤total G z z' i) := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  have g := rowSum p i
  have f := many _ g q;have u := (Split601.bounds (cell G z z' i)).2
  obtain ⟨a,b,c⟩ := inequalities p i j
  by_cases h : cell G z z' i j≤4
  · have d : 3≤cell G z z' i j := by have := sum5 _ _ t;simp only [five] at g this;omega
    obtain ⟨s,e,r,w,v,l,m⟩ := grouped _ g (fun x => ⟨(q x).1,by have := t x;omega⟩)
    change spread G z z' i=_ at l
    apply compactArith _ _ _ _ _ _ ⟨f,u⟩ ⟨d,h⟩ ⟨s,e,r,w,v⟩ l
    · intro k;have := solitary p i j d k;omega
    intro k;have a := Quarter605.composite p i k;rw [m] at a;exact a
  exact arith _ _ _ _ ⟨f,u⟩ ⟨by omega,y j⟩ (pigeon _ g j t) (tangent _ g j (by omega)) (dispersion _ g j).2 a b

#print axioms triple
#print axioms ledger
#print axioms scalar
#print axioms specialQ
#print axioms ordinaryQ
#print axioms envelope
#print axioms composite
#print axioms refined
#print axioms inequalities
#print axioms oneHeavy
#print axioms solitary
#print axioms arith
#print axioms compactArith
#print axioms mainRow
end Quarter605
