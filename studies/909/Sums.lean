import Star
set_option maxHeartbeats 4500000
namespace Capacity909
open Star908

variable {α β : Type}

theorem sumLe (xs : List α) (f g : α → Nat) (p : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a l ih =>
    have aa := p a (by simp)
    have bb := ih (fun x hx => p x (by simp [hx]))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem sumEq (xs : List α) (f g : α → Nat) (p : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left p)

theorem constant (l : List α) (n : Nat) :
    total l (fun _ => n) = l.length*n := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem plus (l : List α) (f g : α → Nat) :
    total l (fun x => f x+g x) = total l f+total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem scale (l : List α) (n : Nat) (f : α → Nat) :
    total l (fun x => n*f x) = n*total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem exchange (xs : List α) (ys : List β) (e : α → β → Nat) :
    total xs (fun x => total ys (e x)) = total ys (fun y => total xs (fun x => e x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [constant,Nat.mul_zero]
  | cons a l ih =>
    change total ys (e a) + total l (fun x => total ys (e x)) =
      total ys (fun y => e a y + total l (fun x => e x y))
    rw [plus, ih]

theorem sumMember (xs : List α) (a : α) (f : α → Nat) (ha : a ∈ xs) :
    f a ≤ total xs f := by
  induction xs with
  | nil => simp at ha
  | cons b l ih =>
    change f a ≤ f b + total l f
    rcases List.mem_cons.mp ha with h | h
    · rw [h]; omega
    · have := ih h
      omega

theorem allTight (l : List α) (f g : α → Nat) (le : ∀ x ∈ l, f x ≤ g x)
    (eq : total l f = total l g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := le a (by simp)
    have j : ∀ x ∈ t, f x ≤ g x := fun x hx => le x (by simp [hx])
    have k := sumLe t f g j
    change f a + total t f = g a + total t g at eq
    intro x hx
    rcases List.mem_cons.mp hx with q|q
    · rw [q]; omega
    · exact ih j (by omega) x q

-- e x u is the incidence from a marked cell x to a client u.
def deg (e : α → α → Nat) (xs : List α) (u : α) :=
  total xs (fun x => e x u)

theorem count (e : α → α → Nat) (xs ys : List α) (n : Nat)
    (col : ∀ x∈xs, total ys (e x)=n) :
    total ys (deg e xs) = xs.length*n := by
  unfold deg
  rw [←exchange]
  exact (sumEq xs _ (fun _ => n) col).trans (constant xs n)

-- Two-step walks from one marked endpoint to another, including returns.
def walks (e : α → α → Nat) (ys : List α) (x z : α) :=
  total ys (fun u => e x u*e z u)

theorem twice (e : α → α → Nat) (xs ys : List α) :
    total xs (fun x => total xs (walks e ys x)) =
    total ys (fun u => deg e xs u * deg e xs u) := by
  have one : ∀ x, total xs (walks e ys x) =
      total ys (fun u => e x u * deg e xs u) := by
    intro x
    unfold walks deg
    rw [exchange xs ys (fun z u => e x u * e z u)]
    exact sumEq ys _ _ (fun u _ => scale xs (e x u) (fun z => e z u))
  rw [sumEq xs _ _ (fun x _ => one x)]
  rw [exchange xs ys (fun x u => e x u * deg e xs u)]
  apply sumEq
  intro u _
  rw [sumEq xs _ (fun x => deg e xs u * e x u) (fun x _ => Nat.mul_comm _ _)]
  exact scale xs (deg e xs u) (fun x => e x u)

theorem diag (e : α → α → Nat) (ys : List α) (x : α)
    (binary : ∀ u, e x u≤1) : walks e ys x x = total ys (e x) := by
  apply sumEq
  intro u _
  have : e x u=0 ∨ e x u=1 := by have := binary u; omega
  rcases this with h|h <;> simp [h]

end Capacity909

#print axioms Capacity909.sumLe
#print axioms Capacity909.sumEq
#print axioms Capacity909.constant
#print axioms Capacity909.plus
#print axioms Capacity909.scale
#print axioms Capacity909.exchange
#print axioms Capacity909.sumMember
#print axioms Capacity909.allTight
#print axioms Capacity909.count
#print axioms Capacity909.twice
#print axioms Capacity909.diag
