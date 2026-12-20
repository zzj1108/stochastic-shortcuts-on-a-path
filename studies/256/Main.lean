import Std
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Spread
variable {α β : Type}
def total (xs : List α) (f : α → Nat) := (xs.map f).sum
theorem linear (xs : List α) (c d : Nat) (f : α → Nat) :
    total xs (fun x => c * f x + d) = c * total xs f + xs.length*d := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at *
    omega

theorem mono (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem plus (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem lower (xs : List α) (f : α → Nat) (d : Nat) (h : ∀ x ∈ xs, d ≤ f x) :
    xs.length * d ≤ total xs f := by
  have t := mono xs (fun _ => 0 * 0 + d) f (by simpa)
  rw [linear xs 0 d (fun _ => 0)] at t
  simpa using t

theorem addComm (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons a ys ih => simpa [total] using ih
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
        total ys (fun y => f a y + total xs (fun x => f x y))
    rw [plus,ih]

theorem constSum (l : List α) (n : Nat) : total l (fun _ => n) = l.length*n := by
  simpa using linear l 0 n (fun _ => 0)
theorem same (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)
theorem term (l : List α) (f : α → Nat) (x : α) (h : x ∈ l) : f x ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    change f x ≤ f a + total l f
    rcases List.mem_cons.mp h with rfl | hx
    · omega
    · have := ih hx;omega

-- The off-diagonal equation for two disjoint lines.
theorem hit (v : List α) (A : α → α → Nat) (i j : α)
    (eq : total v (fun z => A z i * A z j) + A i j = 1)
    (mem : i ∈ v) :
    ∃ z ∈ v, (z=i ∨ A z i≠0) ∧ (z=j ∨ A z j≠0) := by
  by_cases pos : A i j ≠ 0
  · exact ⟨i,mem,.inl rfl,.inr pos⟩
  apply Classical.byContradiction
  intro h
  have k := same v (fun z => A z i * A z j) (fun _ => 0) (by
    intro z hz
    by_cases b : A z i = 0
    · simp [b]
    by_cases c : A z j = 0
    · simp [c]
    exact False.elim (h ⟨z,hz,.inr b,.inr c⟩))
  rw [k,constSum] at eq; have t : A i j=0 := by omega
  rw [t] at eq
  simp at eq

-- An abstract spread visits every test point once.
theorem visits (l : List α) (p : List β) (C : α → β → Nat)
    (partition : ∀ x ∈ p, total l (fun i => C i x) = 1) :
    total l (fun i => total p (C i)) = p.length := by
  rw [addComm,same p _ (fun _ => 1) partition,constSum,Nat.mul_one]

theorem modular (l : List α) (n k neg pos : α → Nat)
    (size : l.length=50) (sum : total l n=57)
    (rule : ∀ x ∈ l, n x+neg x = 1+7*k x+pos x) :
    57+total l neg = 50+7*total l k+total l pos := by
  have h := same l (fun x => n x+neg x) (fun x => (7*k x+1)+pos x) (by
    intro x hx;have := rule x hx;dsimp;omega)
  rw [plus,plus,linear,sum,size] at h;omega

theorem block (l : List α) (p : List β) (C : α → β → Nat)
    (k neg pos : α → Nat) (i j : α)
    (size : l.length=50) (test : p.length=57)
    (partition : ∀ x ∈ p, total l (fun r => C r x)=1)
    (rule : ∀ x ∈ l, total p (C x)+neg x = 1+7*k x+pos x)
    (a b : β) (ca : total l (fun x => C x a)=1) (cb : total l (fun x => C x b)=1)
    (source : ∀ x ∈ l, pos x ≤ C x a ∧ neg x ≤ C x b)
    (hi : i ∈ l) (hj : j ∈ l) (fixed : C i a=1) (nochange : pos i=0)
    (lost : neg j=1) : False := by
  have h := modular l _ k neg pos size ((visits l p C partition).trans test) rule
  have n := mono l neg (fun x => C x b) (fun x hx => (source x hx).2)
  have m := term l neg j hj
  let rem := fun x => C x a - pos x
  have r := same l (fun x => pos x+rem x) (fun x => C x a) (by
    intro x hx
    exact Nat.add_sub_of_le (source x hx).1)
  rw [plus] at r
  have u := term l rem i hi
  have v : rem i=1 := by simp [rem,fixed,nochange]
  omega

theorem obstruction (v : List α) (A : α → α → Nat) (i j : α)
    (eq : total v (fun z => A z i * A z j)+A i j=1) (hi : i ∈ v)
    (family : α → List α)
    (includeLine : ∀ z ∈ v, ∀ r, z=r ∨ A z r≠0 → r ∈ family z)
    (p : List β) (C : α → β → Nat) (k neg pos : α → Nat)
    (a b : β) (test : p.length=57)
    (spread : ∀ z ∈ v, (family z).length=50 ∧
      (∀ x : β, total (family z) (fun r => C r x)=1) ∧
      ∀ x ∈ family z, (total p (C x)+neg x = 1+7*k x+pos x) ∧
        pos x ≤ C x a ∧ neg x ≤ C x b)
    (fixed : C i a=1) (nochange : pos i=0) (lost : neg j=1) : False := by
  obtain ⟨z,hz,s,t⟩ := hit v A i j eq hi
  obtain ⟨size,c,u⟩ := spread z hz
  exact block _ p C k neg pos i j size test (fun x _ => c x) (fun x hx => (u x hx).1)
    a b (c a) (c b) (fun x hx => (u x hx).2)
    (includeLine z hz i s) (includeLine z hz j t) fixed nochange lost

#print axioms hit
#print axioms visits
#print axioms modular
#print axioms block
#print axioms obstruction
end Spread
