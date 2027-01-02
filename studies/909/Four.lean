import Unique
set_option maxHeartbeats 4000000
namespace Four909
open Star908 Capacity909
variable {G : Graph}

-- One of the four possibly mixed rows is distinguished. The fifth
-- row in Frame is always crossing, so no client can meet four S cells.
structure View (G : Graph) where
  d : Frame G
  slots : ∀ u∈d.A, q d u≤3
  home : ∀ x∈d.H, x∈d.A ∧ b d x=0
  -- A pair in different rows with different tails and heads has
  -- exactly one direct or two-step connection, with an internal client.
  distinct : ((d.A++d.I).map Arc.site).Nodup
  apart : ∀ x∈d.H, ∀ y∈d.S, x.site≠y.site
  through : ∀ x∈d.H, ∀ y∈d.S,
    G.adj x.site y.site ∨ ∃ u∈d.A++d.I, G.adj x.site u.site ∧ G.adj y.site u.site

theorem path (v : View G) (x : Arc) (hx : x∈v.d.H) (y : Arc) (hy : y∈v.d.S) :
    edge G y x + walks (edge G) v.d.A x y + walks (edge G) v.d.I x y = 1 :=
  Path909.separated _ _ _ _ v.distinct (v.apart x hx y hy) (v.through x hx y hy)

noncomputable def allFour (v : View G) (u : Arc) : Nat :=
  if b v.d u + q v.d u=4 then 1 else 0

noncomputable def F (v : View G) := total v.d.A (allFour v)
noncomputable def D (v : View G) := total v.d.H (q v.d)
def N (v : View G) := v.d.H.length

theorem degrees (v : View G) : D v≤2*N v := by
  have z := sumLe v.d.H (q v.d) (fun _ => 2) (by
    intro x h
    obtain ⟨a,bx⟩ := v.home x h
    have := parity v.d x a
    have := v.slots x a
    change q v.d x≤2
    omega)
  rw [constant,Nat.mul_comm] at z
  exact z

theorem productCount (v : View G) (ys : List Arc) :
    total v.d.H (fun x => total v.d.S (walks (edge G) ys x)) =
    total ys (fun u => b v.d u * q v.d u) := by
  have a : ∀ x, total v.d.S (walks (edge G) ys x) =
      total ys (fun u => edge G x u * q v.d u) := by
    intro x
    unfold walks q deg
    rw [exchange v.d.S ys (fun z u => edge G x u * edge G z u)]
    exact sumEq ys _ _ (fun u _ => scale v.d.S (edge G x u) (fun z => edge G z u))
  rw [sumEq v.d.H _ _ (fun x _ => a x)]
  rw [exchange v.d.H ys (fun x u => edge G x u * q v.d u)]
  apply sumEq
  intro u _
  rw [sumEq v.d.H _ (fun x => q v.d u * edge G x u) (fun x _ => Nat.mul_comm _ _)]
  rw [scale,Nat.mul_comm]
  rfl

theorem localProduct (v : View G) (u : Arc) (m : u∈v.d.A) :
    b v.d u * q v.d u=b v.d u+2*allFour v u := by
  have w := parity v.d u m
  have t := v.slots u m
  have p : b v.d u≤1 := v.d.slotH u m
  unfold allFour
  rcases show b v.d u=0 ∨ b v.d u=1 by omega with a|a <;>
    rw [a] <;> split <;> omega

theorem dots (v : View G) :
    total v.d.A (fun u => b v.d u * q v.d u)=N v*28+2*F v ∧
    total v.d.I (fun u => b v.d u * q v.d u)=0 := by
  constructor
  · rw [sumEq v.d.A _ _ (localProduct v),plus,scale]
    unfold b
    rw [count _ _ _ _ v.d.liveH]
    rfl
  · have eq := sumEq v.d.I (fun u => b v.d u * q v.d u) (fun _ => 0) (by
      intro u hu
      have := quiet v.d u hu
      rcases show b v.d u=0 ∨ q v.d u=0 by omega with e|e <;> simp [e])
    rw [eq,constant,Nat.mul_zero]

theorem fourCount (v : View G) :
    D v+2*F v + N v*N v = 28*N v := by
  have a : ∀ x∈v.d.H,
      q v.d x + total v.d.S (walks (edge G) v.d.A x) +
        total v.d.S (walks (edge G) v.d.I x) = v.d.S.length := by
    intro x hx
    have z := sumEq v.d.S _ (fun _ => 1) (path v x hx)
    rw [plus,plus,constant,Nat.mul_one] at z
    exact z
  have z := sumEq v.d.H _ (fun _ => v.d.S.length) a
  rw [plus,plus,constant,productCount,productCount,(dots v).1,(dots v).2] at z
  have r := congrArg (fun t => v.d.H.length*t) v.d.partition
  simp only [Nat.mul_add] at r
  unfold D N at *
  omega

-- One entry per client of row i. seen records its contact with the
-- marked cells in j, owned records its membership in the marked set i.
structure Contact where
  degree : Nat
  seen : Nat
  owned : Nat
  even : degree%2=0
  small : degree≤2
  live : seen≤degree
  flag : seen≤1
  bit : owned≤1

def inside (x : Contact) := x.owned*x.degree
def joined (x : Contact) := x.owned*x.seen

theorem localFee (x : Contact) :
    inside x+2*x.seen≤x.degree+2*joined x := by
  have := x.even
  have := x.small
  have := x.live
  have := x.flag
  have := x.bit
  unfold inside joined
  rcases show x.owned=0 ∨ x.owned=1 by omega with h|h <;> rw [h] <;> omega

theorem rowFee (l : List Contact) :
    total l inside+2*total l Contact.seen≤total l Contact.degree+2*total l joined := by
  have z := sumLe l _ _ (fun x _ => localFee x)
  rw [plus,plus,scale,scale] at z
  exact z

structure Compare (x y : View G) where
  clients : List Contact
  four : F x=F y
  degree : total clients Contact.degree+N x=56
  seen : total clients Contact.seen=N y
  within : total clients inside=D x
  back : List Contact
  sameEdges : total clients joined=total back joined
  other : total back inside=D y

theorem reverse (x y : View G) (c : Compare x y) : 2*total c.clients joined≤D y := by
  rw [c.sameEdges,←c.other,←scale]
  apply sumLe
  intro r _
  change 2*(r.owned*r.seen)≤r.owned*r.degree
  have := r.even
  have := r.live
  have := r.flag
  have := r.bit
  rcases show r.owned=0 ∨ r.owned=1 by omega with h|h <;> rw [h] <;> omega

def strength (a : Nat) := a*(28-a)
def allowed (a b : Nat) : Prop :=
  strength a ≤ strength b+2*a ∧ strength a+2*b+a≤strength b+56
instance (a b : Nat) : Decidable (allowed a b) := by unfold allowed; infer_instance

theorem signature (x : View G) : strength (N x)=D x+2*F x := by
  have h := fourCount x
  unfold strength
  rw [Nat.mul_sub,Nat.mul_comm (N x) 28]
  omega

theorem compatible (x y : View G) (c : Compare x y) : allowed (N x) (N y) := by
  have z := rowFee c.clients
  have := c.degree
  have := reverse x y c
  have := degrees x
  rw [c.seen,c.within] at z
  unfold allowed
  rw [signature,signature,c.four]
  omega

end Four909

#print axioms Four909.path
#print axioms Four909.degrees
#print axioms Four909.productCount
#print axioms Four909.localProduct
#print axioms Four909.dots
#print axioms Four909.fourCount
#print axioms Four909.localFee
#print axioms Four909.rowFee
#print axioms Four909.reverse
#print axioms Four909.signature
#print axioms Four909.compatible
