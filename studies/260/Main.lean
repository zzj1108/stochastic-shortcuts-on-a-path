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
theorem squareLine (x : Nat) : 36*x ≤ x*x + 324*bad x := by
  by_cases h : x = 0
  · simp [h]
  simp [bad,h]
  rcases Nat.le_total 18 x with y | y
  · have a := Nat.mul_le_mul_left (x-18) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul y y
    omega
  · have a := Nat.mul_le_mul_left (18-x) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    omega
theorem through22 (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<154) (gap : ∀ x ∈ ray, x=0 ∨ 22≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 22 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

theorem bad22 (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<154) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 22≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (through22 r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem scalar22 : ∀ n : Fin 154, 0 < n.val → 22*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    36*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 324*342 → False := by decide +kernel

structure Census22 (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → 22 ≤ d
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap22 {L : Nat} (c : Census22 L) (pos : 0<L) : 154 ≤ L := by
  by_cases lo : L<154
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 22≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · exact .inr (h d hd z)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 22 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := bad22 rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 22 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 36 * id x + 0) (fun x => x*x + (324*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalar22 ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount22 (P L : Nat) (n : P+L=400) (c : Census22 L) :
    P = 400 ∨ P ≤ 246 := by
  by_cases k : L=0
  · omega
  have h := gap22 c (by omega)
  omega

#print axioms planeCount22
end Gap

namespace Three
open Gap
variable {α β : Type}

-- Equality in a sum of upper bounds, with multiplicity.
theorem tight (r : List α) (f g : α → Nat) (b : ∀ x ∈ r, f x ≤ g x)
    (eq : total r g ≤ total r f) : ∀ x ∈ r, f x = g x := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have ba := b a (by simp)
    have br : ∀ x ∈ r, f x ≤ g x := fun x hx => b x (by simp [hx])
    have s := mono r f g br
    change g a + total r g ≤ f a + total r f at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · exact ih br (by omega) x h

-- Eight pencils, each with at least 49 rows, saturate the 392 occurrences.
theorem saturate (dirs : List α) (n : dirs.length=8) (f : α → Nat)
    (cnt : total dirs f = 392) (atLeast : ∀ x ∈ dirs, 49 ≤ f x) :
    ∀ x ∈ dirs, f x = 49 := by
  have h := tight dirs (fun _ => 0*0+49) f (by simpa) (by
    rw [linear dirs 0 49 (fun _ => 0),cnt,n];simp)
  exact fun x hx => (h x hx).symm

-- Count multiplicity of a line in a multiset of projective lines.
theorem inversion (lines : List α) (B : List β) (m : α → Nat)
    (inc : α → β → Nat) (h : ∀ r ∈ lines, total B (inc r) = 7*m r + 1) :
    total B (fun z => total lines (fun r => inc r z)) =
    7 * total lines m + lines.length := by
  rw [addComm]
  have q : total lines (fun r => total B (inc r)) = total lines (fun r => 7*m r+1) :=
    congrArg List.sum (List.map_congr_left h)
  rw [q,linear,Nat.mul_one]

theorem labels (a b c u v w s : Nat)
    (i : 56+7*a=49+u) (j : 56+7*b=49+v) (k : 56+7*c=49+w)
    (t : u+v+w=56*8-54*7) (side : 56+7*s=42+u+v) :
    a+b+c=7 ∧ s=a+b := by omega

theorem mixed (a b c : Nat) (sum : a+b+c=7) (other : b+c>0)
    (tri : Bool) (bare : Nat)
    (h : if tri then 6*(b+c)+(b+c)+1 ≤ bare else 7*(b+c) ≤ bare) :
    (if tri then 8 else 7) ≤ bare := by
  cases tri <;> simp at * <;> omega

theorem unionCost (d : Nat) (tri : Bool)
    (h : if tri then 8*8≤d+28 else 7*8≤d+21) :
    35 ≤ d ∧ (tri=true → 36≤d) := by cases tri <;> simp at * <;> omega

theorem mixedPlanes (p q r : Nat)
    (hp : q+r>0 → p≤7) (hq : p+r>0 → q≤7) (hr : p+q>0 → r≤7)
    (multiple : (0<p ∧ 0<q) ∨ (0<p ∧ 0<r) ∨ (0<q ∧ 0<r)) :
    p+q+r≤21 := by omega

def exceptional (t : Nat) := if 35≤t then 1 else 0
theorem limit (xs : List Nat) (n : xs.length=7) (s : xs.sum≤202)
    (g : ∀ x ∈ xs, 21≤x) : total xs exceptional ≤ 3 := by
  have u := mono xs (fun x => 14*exceptional x + 21) id (by
    intro x hx
    have y := g x hx
    simp only [exceptional,id];split <;> omega)
  rw [linear,n] at u
  simp [total] at u ⊢
  omega

theorem reference (L a b c : Nat) (lo : L<168)
    (u : a≤3) (v : b≤3) (w : c≤3) :
    (a+b+c)*21 < 400-L-36 := by omega

theorem spreadExclusion (u v w a b c : Nat)
    (tot : u+v+w=14) (i : 49+7*a=49+u) (j : 49+7*b=49+v)
    (k : 49+7*c=49+w) (hu : 0<u) (hv : 0<v) : w=0 := by omega

theorem noChangedRow (realSet fakeSet : α → Prop) (diff : ∃ i, fakeSet i ∧ ¬realSet i)
    (lift : ∀ i, ¬realSet i → ∃ u v w a b c : Nat,
      u+v+w=14 ∧ 49+7*a=49+u ∧ 49+7*b=49+v ∧ 49+7*c=49+w ∧
      0<u ∧ 0<v ∧ (fakeSet i → 0<w)) : False := by
  obtain ⟨i,h,k⟩ := diff
  obtain ⟨u,v,w,a,b,c,t,p,q,r,s,l,z⟩ := lift i k
  have := spreadExclusion u v w a b c t p q r s l
  have := z h
  omega
#print axioms saturate
#print axioms inversion
#print axioms labels
#print axioms mixed
#print axioms unionCost
#print axioms mixedPlanes
#print axioms limit
#print axioms reference
#print axioms noChangedRow
end Three
