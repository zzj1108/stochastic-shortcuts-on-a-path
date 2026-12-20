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
theorem squareLine (x : Nat) : 48*x ≤ x*x + 576*bad x := by
  by_cases h : x = 0
  · simp [h]
  simp [bad,h]
  rcases Nat.le_total 24 x with y | y
  · have a := Nat.mul_le_mul_left (x-24) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul y y
    omega
  · have a := Nat.mul_le_mul_left (24-x) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    omega
theorem through29 (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<203) (gap : ∀ x ∈ ray, x=0 ∨ 29≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 29 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

theorem bad29 (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<203) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 29≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (through29 r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem scalar29 : ∀ n : Fin 203, 0 < n.val → 29*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    48*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 576*342 → False := by decide +kernel

structure Census29 (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → 29 ≤ d
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap29 {L : Nat} (c : Census29 L) (pos : 0<L) : 203 ≤ L := by
  by_cases lo : L<203
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 29≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · exact .inr (h d hd z)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 29 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := bad29 rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 29 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 48 * id x + 0) (fun x => x*x + (576*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalar29 ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount29 (P L : Nat) (n : P+L=400) (c : Census29 L) :
    P = 400 ∨ P ≤ 197 := by
  by_cases k : L=0
  · omega
  have h := gap29 c (by omega)
  omega

#print axioms planeCount29
end Gap

namespace Collision
open Gap

-- Seven affine centres on six parallel classes, with two other classes
-- saturated on the line at infinity.
theorem box (a : Nat) : 4*a ≤ a*(a-1)+6 := by
  by_cases h : a<5
  · have q : ∀ x : Fin 5,4*x.val ≤ x.val*(x.val-1)+6 := by decide
    exact q ⟨a,h⟩
  have b := Nat.mul_le_mul_left a (show 4≤a-1 by omega)
  rw [Nat.mul_comm 4];omega

theorem classCost (ds : List Nat) (s : ds.sum=7) :
    22 ≤ total ds (fun a => a*(a-1)) + 4*ds.length := by
  have g (a : Nat) : 2*a ≤ a*(a-1)+2 := by
    by_cases p : a<3
    · have q : ∀ x : Fin 3,2*x.val ≤ x.val*(x.val-1)+2 := by decide
      exact q ⟨a,p⟩
    have b := Nat.mul_le_mul_left a (show 2≤a-1 by omega)
    rw [Nat.mul_comm 2];omega
  have u := mono ds (fun a => 4*id a+0) (fun a => a*(a-1)+(0*id a+6)) (by
    intro a _;simpa using box a)
  have v := mono ds (fun a => 2*id a+0) (fun a => a*(a-1)+(0*id a+2)) (by
    intro a _;simpa using g a)
  rw [linear,plus,linear] at u v
  simp [total,s] at u v ⊢;omega

theorem sevenBound (e d p : Nat) (two : 14+d≤e)
    (pairs : p≤42) (six : 6*22≤p+4*d) : 37≤e := by omega

-- Nine points, counting the excess over pair subtraction.
theorem nineBound (e extra tr tan : Nat) (base : 36+extra≤e)
    (shape : extra≤1 → tr≤1 ∧ tan=3*tr)
    (odd : extra≤1 → 48≤7*tan+5*tr) : 38≤e := by omega

-- The seven bases through j avoiding i account for t-2 other
-- special entries counted with multiplicity.
theorem bare (t same more : Nat) (ht : 3≤t) (many : t-1≤same)
    (budget : more=0 → same≤t-2) : 1≤more := by omega

theorem weak3 (s u m : Nat)
    (A : (s≤237 ∧ 147+14*u+27*m≤s) ∨ (s≤244 ∧ 147+15*u+28*m≤s)) :
    u+2*m≤6 := by omega
theorem strong3 (s u m : Nat)
    (A : (s≤237 ∧ 147+16*u+27*m≤s) ∨ (s≤244 ∧ 147+17*u+28*m≤s))
    (cap : u+2*m≤6) : u≤5 := by omega

theorem weak4 (s u m : Nat)
    (A : (s≤239 ∧ 182+10*u+23*m≤s) ∨ (s≤238 ∧ 189+9*u+22*m≤s) ∨
      (s≤230 ∧ 196+7*u+20*m≤s) ∨ (s≤236 ∧ 203+7*u+20*m≤s)) :
    u+2*m≤5 := by omega
theorem strong4 (s u m : Nat)
    (A : (s≤239 ∧ 182+12*u+23*m≤s) ∨ (s≤238 ∧ 189+11*u+22*m≤s) ∨
      (s≤230 ∧ 196+9*u+20*m≤s) ∨ (s≤236 ∧ 203+9*u+20*m≤s)) :
    u+2*m≤4 := by omega

theorem threshold3 (v w m n : Nat) (cap : v+w+2*m≤18)
    (off : 155≤n) (demand : 2*n≤21*(v+w)+8*m)
    (left : n≤21*v+8*m) (right : n≤21*w+8*m)
    (lv : v=7 → n+2≤21*v+8*m)
    (lw : w=7 → n+2≤21*w+8*m)
    (both : v=7 → w=7 → 2*n+4≤21*(v+w)+8*m) :
    8≤v ∧ 8≤w := by omega

theorem threshold4 (v w m n : Nat) (cap : v+w+2*m≤20)
    (off : 160≤n) (demand : 2*n≤21*(v+w)+8*m)
    (left : n≤21*v+8*m) (right : n≤21*w+8*m)
    (lv : v=7 → n+4≤21*v+8*m)
    (lw : w=7 → n+4≤21*w+8*m) :
    8≤v ∧ 8≤w := by omega

theorem outside7a (a b c : Nat) (sum : a+b+c=7)
    (x : a≤6) (y : b≤6) (z : c≤6) :
    (0<a ∧ a≤5) ∨ (0<b ∧ b≤5) ∨ (0<c ∧ c≤5) := by omega

def small (x : Nat) := if x≤4 then x else 0
theorem outside7b : ∀ a b c d : Fin 6, a.val+b.val+c.val+d.val=7 →
    2≤small a.val + small b.val + small c.val + small d.val := by decide +kernel

theorem finish (v w m n : Nat) (cap : v+w+2*m≤16)
    (off : 155≤n) (demand : 2*n≤19*(v+w)+8*m) : False := by omega

#print axioms classCost
#print axioms sevenBound
#print axioms nineBound
#print axioms bare
#print axioms weak3
#print axioms strong3
#print axioms weak4
#print axioms strong4
#print axioms threshold3
#print axioms threshold4
#print axioms outside7a
#print axioms outside7b
#print axioms finish
end Collision
