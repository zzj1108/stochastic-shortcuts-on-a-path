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
theorem squareLine (x : Nat) : 42*x ≤ x*x + 441*bad x := by
  by_cases h : x = 0
  · simp [h]
  simp [bad,h]
  rcases Nat.le_total 21 x with y | y
  · have a := Nat.mul_le_mul_left (x-21) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul y y
    omega
  · have a := Nat.mul_le_mul_left (21-x) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    omega
theorem through26 (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<182) (gap : ∀ x ∈ ray, x=0 ∨ 26≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 26 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

theorem bad26 (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<182) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 26≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (through26 r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem scalar26 : ∀ n : Fin 182, 0 < n.val → 26*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    42*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 441*342 → False := by decide +kernel

structure Census26 (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → 26 ≤ d
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap26 {L : Nat} (c : Census26 L) (pos : 0<L) : 182 ≤ L := by
  by_cases lo : L<182
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 26≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · exact .inr (h d hd z)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 26 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := bad26 rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 26 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 42 * id x + 0) (fun x => x*x + (441*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalar26 ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount26 (P L : Nat) (n : P+L=400) (c : Census26 L) :
    P = 400 ∨ P ≤ 218 := by
  by_cases k : L=0
  · omega
  have h := gap26 c (by omega)
  omega

#print axioms planeCount26
end Gap


namespace Adaptive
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

theorem inversion (lines : List α) (B : List β) (m : α → Nat)
    (inc : α → β → Nat) (h : ∀ r ∈ lines, total B (inc r) = 7*m r + 1) :
    total B (fun z => total lines (fun r => inc r z)) =
    7 * total lines m + lines.length := by
  rw [addComm]
  have q : total lines (fun r => total B (inc r)) = total lines (fun r => 7*m r+1) :=
    congrArg List.sum (List.map_congr_left h)
  rw [q,linear,Nat.mul_one]

theorem localScore (rows : List α) (cost hit : α → Nat)
    (bound : ∀ r ∈ rows, cost r ≤ 420 * hit r)
    (k : Nat) (pairCount : total rows cost = 49 * 8 * 420 * k)
    (rep : total rows hit = 392 * k) :
    ∀ r ∈ rows, cost r = 420 * hit r := by
  apply tight _ _ _ bound
  have u := linear rows 420 0 hit
  simp only [Nat.add_zero,Nat.mul_zero] at u
  rw [u,rep,pairCount];omega

-- A full ordinary pair without irregular witnesses saturates its base.
theorem prune (base emptyPair otherPair : Nat)
    (p : base + emptyPair=49) (q : base + otherPair=49) (h : emptyPair=0) :
    otherPair=0 := by omega

-- Nonnegative multiplicities can be removed in arbitrarily many rounds.
theorem remove (xs : List α) (m : α → Nat) (round : α → Nat)
    (step : ∀ a ∈ xs, (∀ b ∈ xs, round b<round a → m b=0) → m a=0) :
    ∀ a ∈ xs, m a=0 := by
  have aux : ∀ n : Nat, ∀ a ∈ xs, round a < n → m a=0 := by
    intro n
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro a ha lt
      apply step a ha
      intro b hb l
      exact ih b hb (by omega)
  exact fun a h => aux (round a+1) a h (by omega)

theorem singleton (onRay other n : Nat) (fix : onRay=7*7)
    (all : onRay+other=49) (pos : n≤other) : n=0 := by omega

theorem threeCost (L v b : Nat) (cap : L<202)
    (shape : (147+14*b≤v ∧ v+21=L+49) ∨ (147+15*b≤v ∧ v+21=L+56)) : b≤5 := by omega

theorem impossibleIncidence (L k off : Nat) (cap : L<202)
    (planes : off + L + 36=400) (bad : k≤15)
    (need : 2*off≤21*k) : False := by omega

theorem pairedLabels (f g n : Nat) (h : 49+7*n=42+f+g)
    (a : n=0) (b : 7≤f) : g=0 := by omega

theorem onePure (s b : Nat) (cap : s≤226) (need : 35*b≤s) : b<7 := by omega
#print axioms localScore
#print axioms prune
#print axioms remove
#print axioms singleton
#print axioms threeCost
#print axioms impossibleIncidence
#print axioms pairedLabels
#print axioms onePure
end Adaptive
