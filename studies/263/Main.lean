import Std
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Gap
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

-- Every point in an eight-point noncollinear trace sees seven other points.
def bad (x : Nat) : Nat := if x=0 then 0 else 1

theorem rayBound (ray : List Nat) (n : ray.length=7) (h : 0 ∈ ray) :
    total ray bad ≤ 6 := by
  have aux : ∀ l : List Nat, total l bad ≤ l.length := by
    intro l
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      change bad a + total l bad ≤ l.length+1
      unfold bad at *
      split <;> omega
  suffices v : total ray bad < ray.length by omega
  clear n
  induction ray with
  | nil => contradiction
  | cons a l ih =>
    change bad a + total l bad < l.length+1
    have u := aux l
    rcases List.mem_cons.mp h with rfl | h'
    · simp [bad];omega
    · have v := ih h'
      unfold bad at *
      split <;> omega
theorem squareLine (x : Nat) : 46*x ≤ x*x + 529*bad x := by
  by_cases h : x = 0
  · simp [h]
  simp [bad,h]
  rcases Nat.le_total 23 x with y | y
  · have a := Nat.mul_le_mul_left (x-23) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul y y
    omega
  · have a := Nat.mul_le_mul_left (23-x) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    omega
theorem through28 (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<196) (gap : ∀ x ∈ ray, x=0 ∨ 28≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 28 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

theorem bad28 (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<196) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 28≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (through28 r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem scalar28 : ∀ n : Fin 196, 0 < n.val → 28*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    46*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 529*342 → False := by decide +kernel

structure Census28 (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → 28 ≤ d
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap28 {L : Nat} (c : Census28 L) (pos : 0<L) : 196 ≤ L := by
  by_cases lo : L<196
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 28≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · exact .inr (h d hd z)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 28 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := bad28 rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 28 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 46 * id x + 0) (fun x => x*x + (529*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalar28 ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount28 (P L : Nat) (n : P+L=400) (c : Census28 L) :
    P = 400 ∨ P ≤ 204 := by
  by_cases k : L=0
  · omega
  have h := gap28 c (by omega)
  omega

#print axioms planeCount28
end Gap

namespace Pencils
open Gap
-- The noncollinear row through a degree-two direction splits between
-- its two missing lines. A second degree-two direction forces a 6:1 split.
theorem smallPartner (k l d : Nat) (sum : k+l=7)
    (positive : 0<l) (two : l+1≤2) (far : k+1≤d) : k=6 ∧ l=1 ∧ 7≤d := by omega

theorem rectangle (k l : Nat) (s : k+l=7) (p : 0<k) (q : 0<l) :
    (k=1 ∧ l=6) ∨ (k=2 ∧ l=5) ∨ (k=3 ∧ l=4) ∨
    (l=1 ∧ k=6) ∨ (l=2 ∧ k=5) ∨ (l=3 ∧ k=4) := by omega

-- Any two planes of an assigned label meet each plane of another
-- label on the same line inside that other plane.
variable {Q D T : Type}
theorem commonLine (label : Q → D) (onLine : Q → T → Prop)
    (uniq : ∀ a b l m, a≠b → onLine a l → onLine b l →
      onLine a m → onLine b m → l=m)
    (cross : ∀ d t, label t≠d →
      ∃ l, onLine t l ∧ ∀ u, label u=d → onLine u l)
    (a b c : Q) (ne : a≠b) (same : label b=label a) (diff : label c≠label a) :
    ∃ l, ∀ u, onLine u l := by
  obtain ⟨l,_,h⟩ := cross (label a) c diff
  refine ⟨l,?_⟩
  intro u
  by_cases g : label u=label a
  · exact h u g
  obtain ⟨m,v,w⟩ := cross (label a) u g
  have eq := uniq a b l m ne (h a rfl) (h b same) (w a rfl) (w b same)
  rw [eq];exact v

theorem impurity (e off r : Nat) (ray : r≤1) (n : off+r+e=57)
    (cost : off≤8 ∨ (r=0 ∧ 64≤e+28) ∨ (r=1 ∧ 56≤e+21)) :
    off≤21 ∧ 35≤e ∧ (r=0 → 36≤e) := by
  omega

theorem fourBudget (a s L : Nat) (bound : L<201) (sum : 26+s≤L+56)
    (need : 182+10*a≤s) : a≤4 := by omega

theorem fourIncidence (a b c d L e off : Nat) (lo : L<201)
    (x : a≤4) (y : b≤4) (z : c≤4) (w : d≤4)
    (pos : 26≤e) (eq : off+L+57=400+e)
    (count : 2*off≤21*(a+b+c+d)) : False := by omega

theorem anchors (bad s : Nat) (budget : s≤230)
    (cost : 35*bad≤s) : bad<7 := by omega
theorem splitSpread (a b c d i j k l : Nat)
    (total : a+b+c+d=21)
    (mul : a=7*i ∧ b=7*j ∧ c=7*k ∧ d=7*l)
    (hit : 0<a ∧ 0<b ∧ 0<c) : d=0 := by omega
#print axioms smallPartner
#print axioms rectangle
#print axioms commonLine
#print axioms impurity
#print axioms fourBudget
#print axioms fourIncidence
#print axioms anchors
#print axioms splitSpread
end Pencils
