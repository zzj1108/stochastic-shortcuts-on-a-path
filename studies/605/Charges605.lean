import P604
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Charges605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

def hit (x : Int) : Int := if x≥3 then 1 else 0
def bulk (v : I → Int) := five (fun j => hit (v j))
def val (x : Int) := x*(11-x)
def select (x : Int) := if x≥3 then val x else if x=2 then 2 else 0
def target (v : I → Int) := five (fun j => select (v j))
def bill (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  6*price G z z' i x-rep G z i x
def net (G : Graph V) (z z' : V → Zone) (i : I) := S G.vs (bill G z z' i)
def face (G : Graph V) (z z' : V → Zone) (i : I) (x : V) (j : I) :=
  if cell G z z' i j≥3 then diffPair (r G z i x) (u G z z' i x j)
  else w G z z' i j x
theorem repNN (G : Graph V) (z : V → Zone) (i : I) (x : V) : 0≤rep G z i x := gap _
theorem dominated (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :
    rep G z i x≤price G z z' i x := by
  have a := Column602.gap5 _ 0 (fun j => repNN G z' j x)
  unfold price;rcases blk z i x with b|⟨b,_⟩ <;> rw [b] <;> omega
theorem nonnegative (G : Graph V) (z z' : V → Zone) (i : I) :
    5*fee G z z' i≤net G z z' i := by
  have h := mono G.vs (dominated G z z' i)
  unfold fee net bill;rw [sub,scale];omega
theorem identity (H : LocalData G z) (z' : V → Zone) (i : I) :
    net G z z' i=6*fee G z z' i-20*delta G z i := by
  unfold net bill fee;rw [sub,scale,show S G.vs (rep G z i)=20*delta G z i from repeats (build H) i]
theorem budget (H : LocalData G z) (J : LocalData G z') :
    five (net G z z')≤120*(1100-M G z-M G z')-20*(550-M G z) := by
  have t := totalPay H J
  simp only [five,identity H,delta,M] at t ⊢;omega
theorem twoBudgets (H : LocalData G z) (J : LocalData G z') :
    five (net G z z')+five (net G z' z)≤220*(1100-M G z-M G z') := by
  have := budget H J;have := budget J H;omega
theorem atom (u : Int) (a : 0≤u ∧ u≤5) :
    diffPair 5 u≤fac u+4 := by
  have t : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
  rcases t with h|h|h|h|h|h <;> subst u <;> decide

variable (p : Duo G z z')
include p
theorem selected (i j : I) : 20*select (cell G z z' i j) ≤ S G.vs (fun x => face G z z' i x j) := by
  unfold face select;by_cases h : cell G z z' i j≥3
  · simp only [if_pos h,val,pairTotal p,Int.le_refl]
  simp only [if_neg h,sumW p];split
  · next e => have := smallCell p i j (Or.inl e);omega
  have := excNN p i j;omega
theorem collected (i : I) :
    20*target (cell G z z' i)≤ S G.vs (fun x => five (face G z z' i x)) := by
  have a := sum5 _ _ (selected p i)
  simp only [target,five,add] at a ⊢;omega
theorem whole (i : I) (x : V) :
    five (fun j => diffPair (r G z i x) (u G z z' i x j))=sep G z z' i x := by
  let t := r G z i x
  let v := u G z z' i x
  have d : five v=t := (summary p i x).1
  have b := congrArg (fun a => a*(t-1)) d
  change five (fun j => diffPair t (v j))=quad t v
  simp only [quad,fac,five,diffPair,Int.add_mul,Int.mul_sub,Int.mul_one] at b ⊢;omega
theorem crossed (i j : I) (x : V) :
    0≤diffPair (r G z i x) (u G z z' i x j) := by
  obtain ⟨a,b⟩ := summary p i x
  have d := FromRim.bounds _ b j
  exact Int.mul_nonneg (b j) (by omega)
theorem looseFace (i : I) (x : V) :
    five (face G z z' i x)≤sep G z z' i x+errorSum G z z' i x := by
  have k (j : I) : face G z z' i x j ≤
      diffPair (r G z i x) (u G z z' i x j)+w G z z' i j x := by
    have := crossed p i j x;have := wNN p i j x;unfold face;split <;> omega
  have a := sum5 _ _ k
  rw [←whole p];simp only [five,errorSum] at a ⊢;omega
theorem ordinary (i : I) (x : V) (q : z x≠.block i) :
    sep G z z' i x+errorSum G z z' i x=price G z z' i x ∧
      bill G z z' i x=5*price G z z' i x := by
  have e : P z i x=0 := if_neg q
  have b := link (G:=G) (z:=z) (z':=z') i x
  rw [e,(colorRange p.H i x e).2.2] at b
  simp only [price,bill,e,Int.zero_mul,Int.add_zero,Int.sub_zero] at b ⊢;omega
theorem special (i : I) (x : V) (q : z x=.block i) :
    bill G z z' i x=6*price G z z' i x ∧
    sep G z z' i x+price G z z' i x=20-20*B z' x := by
  have b := link (G:=G) (z:=z) (z':=z') i x
  obtain ⟨m,t⟩ := oldBlock p i x q
  rw [t,m,show P z i x=1 from if_pos q] at b
  have k : rep G z i x=0 := by simp [rep,FromRim.residual,q]
  simp only [bill,k,fac] at b ⊢;omega
theorem star (i j : I) (x : V) :
    20*diffPair (r G z i x) (u G z z' i x j)≤6*sep G z z' i x+bill G z z' i x := by
  by_cases a : z x=.block i
  · have := (special p i x a).1;have := (prices p i j x).1;omega
  obtain ⟨k,h⟩ := summary p i x
  have := splitFac _ h _ k j
  have := penalty p i x
  have := ordinary p i x a
  unfold sep at *;omega
theorem dominant (i j : I) : 400*val (cell G z z' i j) ≤120*spread G z z' i+net G z z' i := by
  have t := mono G.vs (star p i j)
  rw [scale,add,scale,pairTotal p,sepTotal p] at t;unfold val net;omega


theorem divers (i : I) (x : V) (q : z x=.block i) (b : B z' x=0) :
    five (face G z z' i x)≤price G z z' i x+4*bulk (cell G z z' i) := by
  obtain ⟨h,g⟩ := oldBlock p i x q
  obtain ⟨t,k⟩ := summary p i x
  have s (j : I) : face G z z' i x j≤w G z z' i j x+4*hit (cell G z z' i j) := by
    unfold face hit;split
    · have a := FromRim.bounds _ k j
      have d : P z' j x=0 := by
        have a := FromRim.bounds (fun l => P z' l x) (fun l => by dsimp only;have := blk z' l x;omega) j
        change _≤B z' x at a;have := blk z' j x;omega
      rw [h];unfold Price604.w;rw [d,Int.mul_zero,Int.mul_zero,Int.sub_zero,Int.mul_one]
      exact atom _ ⟨k j,by omega⟩
    omega
  have a := sum5 _ _ s
  simp only [errorSum,bulk,five] at g a ⊢;omega
theorem envelope (i : I) (x : V) (m : 1≤bulk (cell G z z' i)) :
    let k := bulk (cell G z z' i)
    30*five (face G z z' i x)≤6*k*sep G z z' i x+(5+k)*bill G z z' i x := by
  dsimp only
  let k := bulk (cell G z z' i)
  let c := sep G z z' i x
  let l := price G z z' i x
  let t := five (face G z z' i x)
  have s : 0≤c := by rw [show c=sep G z z' i x from rfl,←whole p];exact Column602.gap5 _ 0 (fun j => crossed p i j x)
  have d : 0≤l := payNN _ _ _ _ _
  have f : t≤c+errorSum G z z' i x := looseFace p i x
  have posk : 1≤k := m
  change 30*t≤6*k*c+(5+k)*bill G z z' i x
  by_cases q : z x=.block i
  · have a : bill G z z' i x=6*l ∧ c+l=20-20*B z' x := special p i x q
    have e : errorSum G z z' i x=l := (oldBlock p i x q).2
    rw [a.1,Int.add_mul,Int.mul_left_comm k 6,Int.mul_assoc 6 k c]
    have y := congrArg (fun h : Int => k*h) a.2
    simp only [Int.mul_add,Int.mul_sub] at y
    rcases bBit z' x with b|b
    · have j : t≤l+4*k := divers p i x q b
      rw [b,Int.mul_zero] at y;omega
    rw [b,Int.mul_one] at y;omega
  have a : c+errorSum G z z' i x=l ∧ bill G z z' i x=5*l := ordinary p i x q
  have b := Int.mul_nonneg (show 0≤k-1 by omega) d
  have w := Int.mul_nonneg (show 0≤k by omega) s
  rw [Int.sub_mul,Int.one_mul] at b
  rw [a.2,Int.add_mul,Int.mul_left_comm k 5,Int.mul_assoc 6 k c]
  omega
theorem composite (i : I) (m : 1≤bulk (cell G z z' i)) :
    let k := bulk (cell G z z' i)
    600*target (cell G z z' i)≤120*k*spread G z z' i+(5+k)*net G z z' i := by
  have a := mono G.vs (fun x => envelope p i x m)
  rw [scale,add,scale,scale,sepTotal p] at a
  have b := collected p i
  dsimp only;unfold net
  rw [Int.mul_assoc 120]
  rw [Int.mul_assoc 6,Int.mul_left_comm (bulk _) 20] at a;omega


#print axioms repNN
#print axioms dominated
#print axioms nonnegative
#print axioms identity
#print axioms budget
#print axioms twoBudgets
#print axioms atom
#print axioms selected
#print axioms collected
#print axioms whole
#print axioms crossed
#print axioms looseFace
#print axioms ordinary
#print axioms special
#print axioms star
#print axioms dominant
#print axioms divers
#print axioms envelope
#print axioms composite
end Charges605
