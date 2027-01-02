import Costs
set_option maxHeartbeats 4000000
namespace Joint908
open Star908 Costs908 Repair908

theorem small (l : List Column) (h : ∀ p ∈ l, p.m≤3) :
    total l sq+6*l.length≤4*total l Column.m := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    have x := h p (by simp)
    have y := (charges p).1
    have z : sq p+6≤4*p.m := by
      unfold sq
      rcases show p.m=2 ∨ p.m=3 by omega with u|u <;> rw [u] <;> omega
    have := ih (fun a m => h a (by simp [m]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem splitFive (c : Projection) (r : c.r=5) :
    130≤c.errors ∨ (c.used=5 ∧ ∃ p∈c.xs, p.m=4) := by
  have sub : ∀ p ∈ c.xs, p.m≤4 := by
    intro p hp
    have := c.support p hp
    omega
  have u := c.nonzero
  have g := (addUp c.xs).2.2.2.2 sub
  rw [c.length,c.weight,c.tests] at g
  have b := c.pairs
  by_cases k : c.used=5
  · right
    refine ⟨k,?_⟩
    apply Classical.byContradiction
    intro bad
    have a := small c.xs (by
      intro p hp
      have z : p.m≠4 := fun h => bad ⟨p,hp,h⟩
      have := sub p hp
      omega)
    rw [c.length,c.weight,k] at a
    rw [k] at b
    omega
  · left
    by_cases x : c.used=4
    · rw [x] at b g
      omega
    · omega

-- A cut with four crossings omits a unique row. The same row
-- contributes one entry of the fee list in each of four other cuts.
structure Link (c : Projection) (p : Column) where
  a : Column
  b : Column
  u : Column
  v : Column
  w : Column
  z : Column
  roster : c.xs.Perm [p,a,b,u,v,w,z]
  through : p.m+a.m+b.m=8
  -- fees are explicitly indexed below, so equal columns may carry distinct fees
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  iu : i ∈ u.fees
  jv : j ∈ v.fees
  kw : k ∈ w.fees
  lz : l ∈ z.fees
  shared : i+j+k+l=p.t

theorem same {x y : List Nat} (h : x.Perm y) : x.sum=y.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b _ => simp only [List.sum_cons]; omega
  | trans _ _ ha hb => exact ha.trans hb

theorem joint (c : Projection) (p : Column) (h : p.m=4) (d : Link c p) :
    126≤c.errors ∧ (c.errors=126 → p.t=64 ∧ d.a.t=76 ∧ d.b.t=76 ∧
      d.u.t=56+d.i ∧ d.v.t=56+d.j ∧ d.w.t=56+d.k ∧ d.z.t=56+d.l) := by
  have eq := same (d.roster.map Column.t)
  change total c.xs Column.t = _ at eq
  rw [c.tests] at eq
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at eq
  have m := d.through
  have fa := charges d.a
  have fb := charges d.b
  have fp := (item p).2.2.2.1 (by omega)
  have i := d.u.capacity _ d.iu
  have j := d.v.capacity _ d.jv
  have k := d.w.capacity _ d.kw
  have l := d.z.capacity _ d.lz
  have s := d.shared
  have a := fa.2.2.2.2.2.1 (by omega)
  have b := fb.2.2.2.2.2.1 (by omega)
  omega

theorem five (c : Projection) (r : c.r=5)
    (link : c.used=5 → ∀ p ∈ c.xs, p.m=4 → Nonempty (Link c p)) :
    126≤c.errors ∧ 126≤c.changes := by
  have z := c.moved
  rcases splitFive c r with a|⟨u,p,h,x⟩
  · omega
  · obtain ⟨d⟩ := link u p h x
    have := (joint c p x d).1
    omega

def tags := [3,4,5,6,7]
def profile := [[24,4,8,8,12],[8,36,0,12,0],[8,9,33,3,3],[8,1,9,29,9],[8,6,6,4,32]]
def prediction (j : Nat) := tags.map (scalar j)
def actual (j : Nat) := profile.map (fun row =>
  ((row.zip (prediction j)).map fun z => z.1*z.2).sum)
def changes (j : Nat) := ((prediction j).zip (actual j)).map fun z =>
  if z.1=1 then 56-z.2 else z.2
def ok (j : Nat) :=
  let x := prediction j
  let y := actual j
  let t := changes j
  decide (2≤x.sum ∧ x.sum<5 ∧ y.sum=56*x.sum ∧ t.sum%4=0 ∧ 56≤t.sum) &&
    y.all (fun v => decide (v≤56 ∧ v%2=0)) &&
    (x.zip t).all (fun z => decide (z.1=0 ∨ 56+z.2≤t.sum))

theorem tight : profile.map List.sum=[56,56,56,56,56] ∧
    ((List.range 5).map fun j => (profile.map (fun row => row[j]!)).sum)=[56,56,56,56,56] ∧
    ((List.range 7).map fun j => (changes (j+1)).sum).sum=4*126 ∧
    (List.range 7).all (fun j => ok (j+1))=true := by decide +kernel
-- The four cuts detecting a contribute four units for a donor
-- of difference a, two for any other nonzero difference.
def load (a b : Nat) :=
  ((List.range 7).map fun i => scalar (i+1) a * scalar (i+1) b).sum
theorem weights : ∀ a b : Fin 8, a.val≠0 →
    load a.val b.val = if b.val=0 then 0 else if a=b then 4 else 2 :=
  by decide +kernel

structure Client where
  whole : Nat
  half : Nat
  fees : 4*whole+2*half=4

theorem patterns (s : Client) :
    (s.whole=1 ∧ s.half=0) ∨ (s.whole=0 ∧ s.half=2) := by
  have := s.fees
  omega

theorem weightSum (ss : List Client) :
    2*total ss Client.whole+total ss Client.half=2*ss.length := by
  induction ss with
  | nil => simp [total]
  | cons h t ih =>
    have := h.fees
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem profileAtEquality (ss : List Client) (n : ss.length=56)
    (used : total ss Client.whole+total ss Client.half+32=126) :
    total ss Client.whole=18 ∧ total ss Client.half=2*38 := by
  have := weightSum ss
  omega
end Joint908

#print axioms Joint908.small
#print axioms Joint908.splitFive
#print axioms Joint908.same
#print axioms Joint908.joint
#print axioms Joint908.five
#print axioms Joint908.tight
#print axioms Joint908.weights
#print axioms Joint908.patterns
#print axioms Joint908.weightSum
#print axioms Joint908.profileAtEquality
