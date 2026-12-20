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

namespace Sharp
open Gap

-- At m=4 each pair of the four outside points has to meet B inside D.
theorem pairFour (a b : Nat) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h : (4 < a ∧ 4 < b ∧ (a-2)+(b-2)+9 ≤ 14) ∨
      (∃ z, 7 ≤ z*3 ∧ (a-2)+(b-2)+(z-2)+9 ≤ 14)) : a=4 ∧ b=4 := by
  rcases h with v | ⟨z,f,v⟩ <;> omega

-- At each of the four intersections, degree plus identified pairs is at least five.
theorem collapseFour (degrees pairs : List Nat)
    (cost : total degrees (fun x => x-2)+9 ≤ 14)
    (len : degrees.length=4) (budget : pairs.sum ≤ 6)
    (join : 20 ≤ degrees.sum + pairs.sum) : False := by
  have h := mono degrees id (fun z => 1*(z-2)+2) (by intro z _;simp;omega)
  rw [linear] at h
  simp [total,len] at *
  omega

theorem maxSecant (t : Trace 14)
    (collapse : t.m = 4 → ∃ pairs : List Nat, pairs.sum ≤ 6 ∧
      20 ≤ t.degrees.sum+pairs.sum) : t.m=7 := by
  obtain ⟨m,lo,hi,L,n,h,f,g,p⟩ := t
  change m=4 → ∃ pairs : List Nat, pairs.sum ≤ 6 ∧ 20 ≤ L.sum+pairs.sum at collapse
  change m=7
  by_cases k : m ≤ 3
  · have a : ∀ z ∈ L, (if m=2 then 5 else 2) ≤ z-2 := by
      intro z hz
      have u := f z hz
      have v : m=2 ∨ m=3 := by omega
      rcases v with rfl | rfl <;> simp at u ⊢ <;> omega
    have v := lower _ _ _ a
    have b : m=2 ∨ m=3 := by omega
    rcases b with rfl | rfl <;> simp [n] at v <;> omega
  by_cases a : m=4
  · obtain ⟨pairs,hp,hj⟩ := collapse a
    exact (collapseFour L pairs h (by omega) hp hj).elim
  by_cases b : m=7
  · exact b
  obtain ⟨u,v,hu,hv,s⟩ := p (by omega)
  rcases s with q | ⟨z,_,r⟩ <;> omega

theorem pointsAtSeven (d : Nat) (a : 7 ≤ d) (b : d-2+9 ≤ 14) : d=7 := by omega
theorem saturated (d : Nat) (a : 2 ≤ d) (b : (7-2)+(d-2)+9 ≤ 14) : d=2 := by omega

def high (z : Nat) := if z>14 then 1 else 0

theorem upperSquare (z : Nat) (u : z ≤ 57) (a : z=0 ∨ z≥14) :
    z*z+798*bad z ≤ 71*z := by
  rcases a with rfl | p
  · decide
  have q := Nat.mul_le_mul_left (z-14) u
  rw [Nat.sub_mul,Nat.sub_mul] at q
  have r := Nat.mul_le_mul p p
  have s := Nat.mul_le_mul_right z p
  simp [bad,show z ≠ 0 by omega]
  omega

theorem highSquare (z : Nat) (a : z=0 ∨ z≥14) : 14*z+15*high z ≤ z*z := by
  unfold high
  split
  · next p =>
    have r := Nat.mul_le_mul_right z (show 15 ≤ z by omega);omega
  · rcases a with rfl | p
    · decide
    · exact Nat.mul_le_mul_right _ p

theorem profile (ds : List Nat) (_n : ds.length=400)
    (s : total ds id=5586) (q : total ds (fun z => z*z)=81634)
    (v : ∀ z ∈ ds, z ≤ 57 ∧ (z=0 ∨ z≥14)) :
    380 ≤ total ds bad ∧ total ds bad ≤ 394 ∧ total ds high ≤ 228 ∧
    152 + total ds high ≤ total ds bad := by
  have a := mono ds (fun x => x*x+(798*bad x+0)) (fun x => 71 * id x + 0)
    (fun x hx => upperSquare x (v x hx).1 (v x hx).2)
  have b := mono ds (fun x => 32 * id x+0) (fun x => x*x+(256*bad x+0))
    (fun x _ => squareLine x)
  have c := mono ds (fun x => (14*id x+0)+(15*high x+0)) (fun x => x*x)
    (fun x hx => highSquare x (v x hx).2)
  rw [plus,linear,linear,s,q] at a
  rw [linear,plus,linear,s,q] at b
  rw [plus,linear,linear,s,q] at c
  omega

theorem commonAxis {X Plane Line : Type} (good witness : X → Prop)
    (inP : Plane → X → Prop) (inL : Line → X → Prop)
    (many : ∀ p, ∃ x, witness x ∧ ¬inP p x)
    (nonempty : ∃ x, witness x)
    (localPlane : ∀ x, witness x → ∃ p, inP p x ∧ ∀ y, good y → inP p y)
    (meet : ∀ p q, p ≠ q → ∃ l, ∀ y, inP p y → inP q y → inL l y) :
    ∃ l, ∀ y, good y → inL l y := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨p,_,hp⟩ := localPlane x hx
  obtain ⟨z,hz,out⟩ := many p
  obtain ⟨q,hq,t⟩ := localPlane z hz
  have ne : p ≠ q := by intro e;subst q;contradiction
  obtain ⟨l,hl⟩ := meet p q ne
  exact ⟨l,fun y hy => hl y (hp y hy) (t y hy)⟩

theorem forcedLine (good : Nat) (a : 6 ≤ good)
    (h : good ≤ 8) (e : 98 ≤ (8-good)*57) : good=6 := by omega

theorem offAxis (l : List Nat) (len : l.length=7) (s : l.sum=98)
    (v : ∀ x ∈ l, 14 ≤ x) : ∀ x ∈ l, x=14 := by
  suffices h : ∀ r : List Nat, r.sum = r.length*14 →
      (∀ x ∈ r, 14 ≤ x) → ∀ x ∈ r, x=14 by exact h l (by omega) v
  intro r
  induction r with
  | nil => simp
  | cons a r ih =>
    intro t h
    have u := h a (by simp)
    have w : ∀ x ∈ r, 14 ≤ x := fun x hx => h x (by simp [hx])
    have m := lower r id _ w
    simp [total] at m
    simp only [List.sum_cons,List.length_cons,Nat.add_mul] at t
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · omega
    · exact ih (by omega) w y h'

theorem exception (a b : Nat) (s : a+b=98) (u : a≤57) (_v : b≤57)
    (q : 392*14*14+a*a+b*b=81634) : a=49 ∧ b=49 := by
  have h : ∀ x : Fin 58, x.val*x.val + (98-x.val)*(98-x.val)=4802 → x.val=49 := by decide +kernel
  have k := h ⟨a,by omega⟩
  have r : 98-a=b := by omega
  simp only [r] at k
  omega

#print axioms pairFour
#print axioms maxSecant
#print axioms profile
#print axioms commonAxis
#print axioms offAxis
#print axioms forcedLine
#print axioms exception
end Sharp
