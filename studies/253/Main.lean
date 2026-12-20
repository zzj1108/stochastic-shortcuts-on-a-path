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
-- Each incident missing line supplies at most m-1 of them.
theorem spread (hits : List Nat) (m d : Nat) (s : hits.sum = 7)
    (n : hits.length = d) (c : ∀ h ∈ hits, h ≤ m-1) : 7 ≤ d*(m-1) := by
  have u := mono hits id (fun _ => 0 * 0 + (m-1)) (by simpa using c)
  rw [linear hits 0 (m-1) (fun _ => 0)] at u
  simpa [total,s,n] using u

-- A line with eight points in the reference plane, all of missing degree at least two.
theorem slack (ds : List Nat) (e : Nat) (l : ds.length = 8)
    (d : ∀ v ∈ ds, 2 ≤ v) (s : ds.sum=e+7) :
    total ds (fun z => z-2) + 9 = e := by
  have eq : total ds (fun z => (z-2)+2) = ds.sum := by
    unfold total
    have h : ds.map (fun z => (z-2)+2) = ds.map id := by
      apply List.map_congr_left
      intro z hz
      exact Nat.sub_add_cancel (d z hz)
    simp [h]
  have r := linear ds 1 2 (fun z => z-2)
  simp only [Nat.one_mul,l] at r
  omega

-- In the maximum-secant argument, only the following incidence counts are needed.
structure Trace (e : Nat) where
  m : Nat
  lo : 2 ≤ m
  hi : m ≤ 7
  degrees : List Nat
  count : degrees.length = m
  cost : total degrees (fun z => z-2) + 9 ≤ e
  fan : ∀ z ∈ degrees, 7 ≤ z*(m-1)
  outside : m-2+9 ≤ e
  pair : m ≤ 6 → ∃ a b : Nat, m ≤ a ∧ m ≤ b ∧
    ((m < a ∧ m < b ∧ (a-2)+(b-2)+9 ≤ e) ∨
      (∃ z ∈ degrees, (a-2)+(b-2)+(z-2)+9 ≤ e))

theorem localGap {e : Nat} (t : Trace e) : 14 ≤ e := by
  obtain ⟨m,lo,hi,L,n,h,f,g,p⟩ := t
  by_cases k : m ≤ 3
  · have a : ∀ z ∈ L, (if m=2 then 5 else 2) ≤ z-2 := by
      intro z hz
      have u := f z hz
      have v : m=2 ∨ m=3 := by omega
      rcases v with rfl | rfl <;> simp at u ⊢ <;> omega
    have v := lower _ _ _ a
    have b : m=2 ∨ m=3 := by omega
    rcases b with rfl | rfl <;> simp [n] at v <;> omega
  by_cases j : m=7
  · omega
  obtain ⟨a,b,ha,hb,hp⟩ := p (by omega)
  rcases hp with h1 | ⟨z,hz,h2⟩
  · omega
  by_cases k4 : m=4
  · have v := f z hz
    rw [k4] at v
    omega
  omega

theorem throughGood (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<98) (gap : ∀ x ∈ ray, x=0 ∨ 14≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 14 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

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

theorem badTotal (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<98) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 14≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (throughGood r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem squareLine (x : Nat) : 32*x ≤ x*x + 256*bad x := by
  by_cases h : x = 0
  · simp [h]
  simp [bad,h]
  rcases Nat.le_total 16 x with y | y
  · have a := Nat.mul_le_mul_left (x-16) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul y y
    omega
  · have a := Nat.mul_le_mul_left (16-x) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    omega

theorem scalarGap : ∀ n : Fin 98, 0 < n.val → 14*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    32*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 256*342 → False := by decide +kernel

structure Census (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → Nonempty (Trace d)
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap {L : Nat} (c : Census L) (pos : 0<L) : 98 ≤ L := by
  by_cases lo : L<98
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 14≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · obtain ⟨p⟩ := h d hd z; exact .inr (localGap p)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 14 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := badTotal rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 14 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 32 * id x + 0) (fun x => x*x + (256*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalarGap ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount (P L : Nat) (n : P+L=400) (c : Census L) :
    P = 400 ∨ P ≤ 302 := by
  by_cases k : L=0
  · omega
  have h := gap c (by omega)
  omega

theorem switchCount (lost retained planes : Nat)
    (a : lost = 2*(8-1)) (b : retained+lost=57) (c : planes=1+retained*7) :
    planes = 302 := by omega
#print axioms spread
#print axioms slack
#print axioms localGap
#print axioms planeCount
#print axioms switchCount
end Gap
