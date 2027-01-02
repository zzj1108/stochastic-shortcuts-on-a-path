import Repair
set_option maxHeartbeats 4000000
namespace Costs908
open Star908

-- Each of the 56 centres in a predicted crossing row either has
-- a vacancy or receives a mistake from a different row.
theorem clients (errors own good loss : Nat)
    (size : good+loss=56) (inj : good+own≤errors) :
    56+own≤errors+loss := by omega

theorem pool (xs : List Nat) (e : Nat) (cap : ∀ z ∈ xs, 56+z≤e) :
    56*xs.length+xs.sum≤xs.length*e := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have := cap z (by simp)
    have := ih (fun a ha => cap a (by simp [ha]))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul xs.length,Nat.mul_succ]
    omega

structure Column where
  m : Nat
  t : Nat
  quarter : t%4=0
  basic : 56≤t
  other : List Nat
  remainder : m=1 → other.sum=56
  donors : m=1 → ∀ b ∈ other, 56+b≤other.sum
  fees : List Nat
  n : fees.length=m
  sum : 2*fees.sum=t
  capacity : ∀ v ∈ fees, 56+v≤t

theorem budget (p : Column) : p.t≤2*(p.m*(p.t-56)) := by
  have h := pool p.fees p.t p.capacity
  rw [p.n,Nat.mul_comm 56] at h
  have := p.sum
  rw [Nat.mul_sub]
  omega

theorem compare (p : Column) (k : Nat) (h : p.m≤k) :
    p.t≤2*(k*(p.t-56)) :=
  Nat.le_trans (budget p) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h))

theorem charges (p : Column) :
    2≤p.m ∧ 60≤p.t ∧ 68≤p.t+p.m ∧ 80≤p.t+4*p.m ∧
    (p.m≤7 → 64≤p.t) ∧ (p.m=2 → 76≤p.t) ∧ (p.m=3 → 68≤p.t) := by
  have h := p.basic
  have d := p.quarter
  have none : p.m≠1 := by
    intro a
    have v := pool p.other p.other.sum (p.donors a)
    rw [p.remainder a,Nat.mul_comm p.other.length] at v
    omega
  have x : 60≤p.t := by
    by_cases g : p.t=56
    · have v := budget p
      simp [g] at v
    · omega
  have a := compare p 1
  have z := compare p 0
  have b := compare p 2
  have c := compare p 3
  have e := compare p 7
  omega

def sq (p : Column) := p.m*(p.m-1)

theorem item (p : Column) :
    60≤p.t ∧ 68≤p.t+p.m ∧ 80≤p.t+4*p.m ∧
    (p.m≤7 → 64≤p.t) ∧ (p.m≤4 → 104+2*sq p≤p.t+16*p.m) := by
  have := charges p
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro h
  unfold sq
  rcases show p.m=2 ∨ p.m=3 ∨ p.m=4 by omega with a|a|a <;> rw [a] <;> omega

theorem addUp (xs : List Column) :
    60*xs.length≤total xs Column.t ∧
    68*xs.length≤total xs Column.t+total xs Column.m ∧
    80*xs.length≤total xs Column.t+4*total xs Column.m ∧
    ((∀ p ∈ xs, p.m≤7) → 64*xs.length≤total xs Column.t) ∧
    ((∀ p ∈ xs, p.m≤4) →
      104*xs.length+2*total xs sq≤total xs Column.t+16*total xs Column.m) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h := item x
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
      List.forall_mem_cons] at *
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · intro v
      have := ih.2.2.2.1 v.2
      omega
    · intro v
      have := ih.2.2.2.2 v.2
      omega

structure Projection where
  r : Nat
  used : Nat
  changes : Nat
  errors : Nat
  xs : List Column
  length : xs.length=7
  nonzero : used≤r
  support : ∀ p ∈ xs, p.m<r
  weight : total xs Column.m=4*used
  pairs : 2*(used*(used-1))≤total xs sq
  tests : total xs Column.t=4*errors
  moved : errors≤changes

theorem thresholds (c : Projection) :
    105≤c.errors ∧ 119≤c.errors+c.r ∧
    (c.r≤8 → 112≤c.errors) ∧ (c.r≤6 → 116≤c.errors) ∧
    (c.r≤5 → 122≤c.errors) ∧ (c.changes=105 → 14≤c.r) := by
  have a := addUp c.xs
  rw [c.length,c.weight,c.tests] at a
  have h := c.nonzero
  have z := c.moved
  have p := c.pairs
  have u : c.r≤8 → 112≤c.errors := by
    intro x
    have := a.2.2.2.1 (fun t ht => by have := c.support t ht; omega)
    omega
  have v : c.r≤5 → 122≤c.errors := by
    intro x
    have r := a.2.2.2.2 (fun t ht => by have := c.support t ht; omega)
    by_cases eq : c.used=5
    · rw [eq] at p; omega
    · by_cases y : c.used=4
      · rw [y] at p; omega
      · omega
  omega

end Costs908

#print axioms Costs908.clients
#print axioms Costs908.pool
#print axioms Costs908.budget
#print axioms Costs908.compare
#print axioms Costs908.charges
#print axioms Costs908.item
#print axioms Costs908.addUp
#print axioms Costs908.thresholds
