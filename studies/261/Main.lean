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
theorem through25 (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<175) (gap : ∀ x ∈ ray, x=0 ∨ 25≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 25 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

theorem bad25 (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<175) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 25≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (through25 r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem scalar25 : ∀ n : Fin 175, 0 < n.val → 25*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    42*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 441*342 → False := by decide +kernel

structure Census25 (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → 25 ≤ d
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap25 {L : Nat} (c : Census25 L) (pos : 0<L) : 175 ≤ L := by
  by_cases lo : L<175
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 25≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · exact .inr (h d hd z)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 25 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := bad25 rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 25 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 42 * id x + 0) (fun x => x*x + (441*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalar25 ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount25 (P L : Nat) (n : P+L=400) (c : Census25 L) :
    P = 400 ∨ P ≤ 225 := by
  by_cases k : L=0
  · omega
  have h := gap25 c (by omega)
  omega

#print axioms planeCount25
end Gap

namespace Four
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

-- The two totals agree because the row family and 49 copies of each
-- base line have the same replication and pair multiplicities.
theorem zeroScore (rows : List α) (weight size : α → Nat)
    (w : ∀ r ∈ rows, weight r ≤ 210 * size r)
    (pairCount : total rows weight = 49 * (210 * (53*8)))
    (rep : total rows size = 392 * 53) :
    ∀ r ∈ rows, weight r = 210 * size r := by
  apply tight _ _ _ w
  have u := linear rows 210 0 size
  simp only [Nat.add_zero,Nat.mul_zero] at u
  rw [u,rep,pairCount]
  decide

theorem balance (s n k : Nat) (h : k≤6) (div : (7-k)*s = 210*n*(n-1))
    (full : n=8-k) : s=210*n := by
  have s' : 0<7-k ∨ k=7 := by omega
  -- The admissible sizes below have at least two ordinary points.
  rcases s' with p|p
  · have q : n-1=7-k := by omega
    rw [q,Nat.mul_comm (210*n)] at div
    exact Nat.eq_of_mul_eq_mul_left p div
  · subst k;omega

theorem fourLabels (a b c d u v w z m : Nat)
    (ha : 56+7*a=49+u) (hb : 56+7*b=49+v)
    (hc : 56+7*c=49+w) (hd : 56+7*d=49+z)
    (t : u+v+w+z=56*8-53*7) (r : 56+7*m=42+u+v) (q : 7≤m) :
    a+b=7 ∧ c=0 ∧ d=0 := by omega

theorem mixedCost (groups other bare e : Nat) (p : groups + 1 + e = 57)
    (q : groups ≤ 8 ∨ (0<other ∧ 7*other≤bare ∧ (7≤bare → 56≤e+21))) :
    35≤e := by omega

def imp (t : Nat) := if 35≤t then 1 else 0
theorem exceptionalCount (xs : List Nat) (n : xs.length=7) (s : xs.sum≤199)
    (g : ∀ x ∈ xs, 24≤x) : total xs imp ≤ 2 := by
  have u := mono xs (fun x => 11*imp x + 24) id (by
    intro x hx
    have y := g x hx
    simp only [imp,id];split <;> omega)
  rw [linear,n] at u
  simp [total] at u ⊢
  omega
theorem choosePlane (L a b c d : Nat) (lo : L<175)
    (u : a≤2) (v : b≤2) (w : c≤2) (z : d≤2) :
    (a+b+c+d)*21 < 400-L-33 := by omega
theorem impossible (u v w z a b c d : Nat)
    (tot : u+v+w+z=21) (i : 49+7*a=49+u) (j : 49+7*b=49+v)
    (k : 49+7*c=49+w) (l : 49+7*d=49+z) (hu : 0<u) (hv : 0<v)
    (hw : 0<w) (hz : 0<z) : False := by omega
#print axioms zeroScore
#print axioms balance
#print axioms fourLabels
#print axioms mixedCost
#print axioms exceptionalCount
#print axioms choosePlane
#print axioms impossible
end Four

namespace Propagation
open Gap
-- Every pure point consumes seven of a label's 49 lifts.
theorem enough (t bad pure represented : Nat) (n : pure+bad=7*t)
    (cap : pure ≤ 7*represented) (small : bad≤13) :
    t ≤ represented+1 := by omega
-- With one absent label, an omitted ray must have an exclusive represented
-- label. Otherwise all other labels are forced and exhaust the spread.
theorem missing (t represented exclusive : Nat) (lo : t≤represented+1)
    (bound : represented≤t) (disjoint : exclusive≤represented)
    (prop : represented+1=t → t≤exclusive) : represented=t := by omega
theorem capacity (a b c : Nat) (tot : a+b+c=49) (other : b=0 ∧ c=0)
    : a=49 := by omega
theorem cost21 (a e : Nat) (budget : e≤216) (lb : 147+14*a≤e) : a≤4 := by omega
theorem cost24 (a e : Nat) (budget : e≤206) (lb : 168+11*a≤e) : a≤3 := by omega
#print axioms enough
#print axioms missing
#print axioms capacity
#print axioms cost21
#print axioms cost24
end Propagation

namespace Exclusive
open Gap
variable {α β : Type}

theorem insertMap (f : α → β) (inj : ∀ x y, f x=f y → x=y)
    (xs : List α) (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih nd.2⟩
    intro h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
    have := inj b a eq
    subst b
    exact nd.1 hb

theorem bound [DecidableEq β] (xs ys : List β) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a r ih =>
    rw [List.nodup_cons] at nd
    have ha : a ∈ ys := sub (by simp)
    have h := ih (ys.erase a) nd.2 (by
      intro b hb
      have x : b≠a := by intro e;subst b;exact nd.1 hb
      rw [List.mem_erase_of_ne x]
      exact sub (by simp [hb]))
    rw [List.length_erase_of_mem ha] at h
    have u : 0 < ys.length := List.length_pos_of_mem ha
    simp;omega

def outside (P : α → β → Prop) (r : α) (i : β) := ∃ s, s≠r ∧ P s i

-- At most one label is unrepresented. The two spread hypotheses say
-- that deleting a ray leaves a gap, and a unique gap forces that label.
theorem permutation [DecidableEq β] (xs : List α) (ys : List β) (nd : xs.Nodup)
    (allY : ∀ b, b ∈ ys) (len : xs.length=ys.length)
    (P : α → β → Prop)
    (near : ∀ i j, (¬∃ r, P r i) → (¬∃ r, P r j) → i=j)
    (gap : ∀ r, ∃ i, ¬ outside P r i)
    (forced : ∀ r i, (∀ j, j≠i → outside P r j) → P r i) :
    ∃ f : α → β, (∀ i, ∃ r, f r=i) ∧ (∀ r i, P r i ↔ f r=i) := by
  classical
  have ex : ∀ r, ∃ i, P r i ∧ ¬outside P r i := by
    intro r
    obtain ⟨i,hi⟩ := gap r
    by_cases h : P r i
    · exact ⟨i,h,hi⟩
    have miss : ¬∃ s, P s i := by
      rintro ⟨s,hs⟩
      exact hi ⟨s,by intro e;subst s;contradiction,hs⟩
    by_cases v : ∀ j, j≠i → outside P r j
    · exact (h (forced r i v)).elim
    obtain ⟨j,hj⟩ := Classical.not_forall.mp v
    have ne : j≠i := by intro e;exact hj (by intro k;contradiction)
    have no : ¬outside P r j := fun a => hj (fun _ => a)
    by_cases w : P r j
    · exact ⟨j,w,no⟩
    exact (ne (near j i (by
      rintro ⟨s,hs⟩
      exact no ⟨s,by intro e;subst s;contradiction,hs⟩) miss)).elim
  let f := fun r => Classical.choose (ex r)
  have spec : ∀ r, P r (f r) ∧ ¬outside P r (f r) := fun r => Classical.choose_spec (ex r)
  have inj : ∀ x y, f x=f y → x=y := by
    intro x y eq
    apply Classical.byContradiction; intro h
    exact (spec y).2 ⟨x,h,eq ▸ (spec x).1⟩
  have onto : ∀ i, ∃ r, f r=i := by
    intro i
    by_cases h : i ∈ xs.map f
    · obtain ⟨a,_,v⟩ := List.mem_map.mp h
      exact ⟨a,v⟩
    have v := bound (i :: xs.map f) ys (List.nodup_cons.mpr ⟨h,insertMap f inj xs nd⟩)
      (by intro a _;exact allY a)
    simp at v;omega
  refine ⟨f,onto,?_⟩
  intro r i
  constructor
  · intro v
    obtain ⟨s,rfl⟩ := onto i
    by_cases eq : r=s
    · rw [eq]
    exact ((spec s).2 ⟨r,eq,v⟩).elim
  · intro eq;subst i;exact (spec r).1
#print axioms permutation
end Exclusive
