import P906
import Cert
set_option maxHeartbeats 5000000
namespace R907
open S905 S906 C907

structure Edge57 where
  a : Nat
  b : Nat
  ha : 1≤a
  hb : 1≤b
  la : a≤57
  lb : b≤57

def charge (e : Nat) (z : Edge57) := pay e z.a z.b+pay e z.b z.a
def levy (e : Nat) (z : Edge57) := need e z.a+need e z.b
def ends (z : Edge57) := z.a+z.b

theorem allEdges {e : Nat} (h : e≤1) (xs : List Edge57) :
    total xs (levy e)≤total xs (charge e)+g e*total xs ends := by
  induction xs with
  | nil => simp [total]
  | cons z l ih =>
    have k := price h z.ha z.hb z.la z.lb
    change levy e z≤charge e z+g e*ends z at k
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

def internalSq (c : Cell) := if c.flag=1 then c.r*c.r else 0
def income (e : Nat) (c : Cell) := if c.flag=1 then c.r*need e c.r else 0
def lone (c : Cell) := if c.flag=1 ∧ c.r=0 then 1 else 0

theorem cellCharge (e : Nat) (c : Cell) :
    K e*c.flag+beta e*inside c≤income e c+K e*lone c := by
  have := c.small
  rcases show c.flag=0 ∨ c.flag=1 by omega with w|w
  · simp [inside,income,lone,w]
  by_cases u : c.r=0
  · simp [inside,income,lone,w,u]
  · simpa [inside,income,lone,w,u] using
      (funds (e:=e) (a:=c.r) (by omega))

theorem collect (e : Nat) (xs : List Cell) :
    K e*total xs Cell.flag+beta e*total xs inside≤
      total xs (income e)+K e*total xs lone := by
  induction xs with
  | nil => simp [total]
  | cons c l ih =>
    have := cellCharge e c
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

-- A random order gives distinct leading columns. The probability estimate
-- supplying the charge in orders is proved in the paper.
structure Test (e x : Nat) where
  layer : Layer57 x
  edges : List Edge57
  rank : Nat
  orders : List Nat
  sample : 0<orders.length
  leading : ∀ k ∈ orders, k≤rank
  average : orders.length*(total edges (charge e)+K e*total layer.xs lone)
      ≤1000000*orders.sum
  degrees : total edges ends=total layer.xs internalSq
  bill : total edges (levy e)=total layer.xs (income e)

theorem countOrders (r : Nat) (xs : List Nat) (u : ∀ k ∈ xs, k≤r) :
    xs.sum≤xs.length*r := by
  induction xs with
  | nil => simp
  | cons k l ih =>
    have := u k (by simp)
    have := ih (fun a ha => u a (by simp [ha]))
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem evaluate {e x} (z : Test e x) (h : e≤1) :
    K e*x+beta e*z.layer.arcs≤1000000*z.rank+g e*total z.layer.xs internalSq := by
  have q := countOrders z.rank z.orders z.leading
  have p := Nat.le_trans z.average (Nat.mul_le_mul_left 1000000 q)
  rw [← Nat.mul_assoc 1000000 z.orders.length,Nat.mul_comm 1000000 z.orders.length,
    Nat.mul_assoc] at p
  have v := Nat.le_of_mul_le_mul_left p z.sample
  have a := allEdges h z.edges
  rw [z.degrees,z.bill] at a
  have u := collect e z.layer.xs
  rw [z.layer.flags] at u
  unfold Layer57.arcs
  omega

-- On unselected vertices use (2r-t)^2 ≥ 0.
theorem outside (t : Nat) (c : Cell) :
    4*internalSq c+4*t*c.r+t*t*c.flag≤4*(c.r*c.r)+4*t*inside c+t*t := by
  have := c.small
  rcases show c.flag=0 ∨ c.flag=1 by omega with h|h
  · simp only [internalSq,inside,h,if_neg (by decide : (0:Nat)≠1),
      Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
    have m := S905.twice (t:Int) (2*(c.r:Int))
    rw [Int.mul_left_comm (t:Int) 2,Int.mul_assoc 2 (c.r:Int),Int.mul_left_comm (c.r:Int) 2,
      ← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_mul] at m
    rw [Nat.mul_assoc]
    omega
  · simp [internalSq,inside,h]

theorem outsideSum (t : Nat) (xs : List Cell) :
    4*total xs internalSq+4*t*total xs Cell.r+t*t*total xs Cell.flag≤
      4*total xs (fun c => c.r*c.r)+4*t*total xs inside+t*t*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons c l ih =>
    have := outside t c
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem original (z : Test 0 827) : 136≤z.rank := by
  have q := evaluate z (by decide)
  have h := outsideSum 27 z.layer.xs
  rw [z.layer.regular,z.layer.size,z.layer.flags] at h
  have := z.layer.walks
  change 111800*827+11050*total z.layer.xs inside≤
    1000000*z.rank+425*total z.layer.xs internalSq at q
  omega

theorem withMates (x : Nat) (z : Test 1 x) :
    4*37950*x+115*(4*2907*x+2601*x)≤
      4000000*z.rank+115*(4*(56*x+x*x)+2601*3250) := by
  have q := evaluate z (by decide)
  have h := outsideSum 51 z.layer.xs
  rw [z.layer.regular,z.layer.size,z.layer.flags] at h
  have := z.layer.walks
  change 37950*x+5750*total z.layer.xs inside≤
    1000000*z.rank+115*total z.layer.xs internalSq at q
  omega

theorem small (z : Test 1 1612) : 169≤z.rank := by
  have := withMates _ z
  omega

theorem middle (z : Test 1 1680) : 173≤z.rank := by
  have := withMates _ z
  omega

theorem large (z : Test 1 1688) : 174≤z.rank := by
  have := withMates _ z
  omega

variable {α : Type} [Add α] [Mul α] [Zero α] {l : Laws α} {b : Plane l}

-- If a smaller cover existed, enlarge it to 827 before factoring.
theorem coverImpossible (k : Blocks l b) (size : k.p=827)
    (z : Test 0 827) (ones : α) (one : l.rk ones≤1)
    (minor : z.rank=l.rk (k.minor+ones)) : False := by
  have := original z
  have := blockBound k
  have := l.add k.minor ones
  omega

def remnant (k : Blocks l b) := k.B+k.F*k.G

theorem room (k : Blocks l b) : 1520+l.rk (remnant k)≤2*k.p := by
  have base : k.G*k.F=b.M := k.fact.trans (switched b _ _)
  have n : k.F*k.G*(k.F*k.G)=k.F*k.G := by
    rw [← l.assoc,l.assoc k.F k.G k.F,base,k.fg]
  have u : k.B*(k.F*k.G)=k.F*k.G := by rw [← l.assoc,k.row]
  have v : k.F*k.G*k.B=k.F*k.G := by rw [l.assoc,k.col]
  have h := remainder l _ _ k.unit n u v
  rw [k.slots] at h
  have ge := compress l k.G (k.F*k.G) k.F
  rw [← l.assoc k.G k.F,base,k.gf,base,b.size] at ge
  unfold remnant
  omega

structure Paired (k : Blocks l b) (x : Nat) where
  z : Test 1 x
  L : α
  R : α
  ones : α
  one : l.rk ones≤1
  select : z.rank=l.rk (L*remnant k*R+ones)

theorem pairBound {k : Blocks l b} {x} (p : Paired k x) :
    1519+p.z.rank≤2*k.p := by
  have := room k
  have := compress l p.L (remnant k) p.R
  have := l.add (p.L*remnant k*p.R) p.ones
  have := p.select
  have := p.one
  omega

end R907

#print axioms R907.allEdges
#print axioms R907.cellCharge
#print axioms R907.collect
#print axioms R907.countOrders
#print axioms R907.evaluate
#print axioms R907.outside
#print axioms R907.outsideSum
#print axioms R907.original
#print axioms R907.withMates
#print axioms R907.small
#print axioms R907.middle
#print axioms R907.large
#print axioms R907.coverImpossible
#print axioms R907.room
#print axioms R907.pairBound
