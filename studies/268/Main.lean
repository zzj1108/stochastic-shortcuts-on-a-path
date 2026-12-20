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
theorem squareLine (x : Nat) : 50*x ≤ x*x + 625*bad x := by
  by_cases h : x = 0
  · simp [h]
  simp [bad,h]
  rcases Nat.le_total 25 x with y | y
  · have a := Nat.mul_le_mul_left (x-25) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul y y
    omega
  · have a := Nat.mul_le_mul_left (25-x) y
    rw [Nat.sub_mul,Nat.sub_mul] at a
    omega
theorem through30 (ray : List Nat) (L : Nat) (n : ray.length=7)
    (s : ray.sum=L) (low : L<210) (gap : ∀ x ∈ ray, x=0 ∨ 30≤x) :
    0 ∈ ray := by
  by_cases h : 0 ∈ ray
  · exact h
  have a := lower ray id 30 (by
    intro x hx
    have u := gap x hx
    have v : x ≠ 0 := by intro e;subst x;contradiction
    exact u.resolve_left v)
  simp [total,n,s] at a
  omega

theorem bad30 (rays : List (List Nat)) (L : Nat) (n : rays.length=57)
    (low : L<210) (reg : ∀ r ∈ rays, r.length = 7 ∧ r.sum=L ∧ ∀ x ∈ r, x=0 ∨ 30≤x) :
    total rays (fun r => total r bad) ≤ 342 := by
  have u := mono rays (fun r => total r bad) (fun _ => 0 * 0 + 6) (by
    intro r hr
    obtain ⟨a,b,c⟩ := reg r hr
    exact rayBound r a (through30 r L a b low c))
  rw [linear rays 0 6 (fun _ => 0)] at u
  simpa [n] using u

theorem scalar30 : ∀ n : Fin 210, 0 < n.val → 30*(57*n.val) ≤ 8*n.val*n.val+49*n.val →
    50*(57*n.val) ≤ 8*n.val*n.val+49*n.val + 625*342 → False := by decide +kernel

structure Census30 (L : Nat) where
  defects : List Nat
  size : defects.length = 400
  first : total defects id = 57*L
  second : total defects (fun d => d*d) = 8*L*L+49*L
  projection : ∀ d ∈ defects, d ≠ 0 → 30 ≤ d
  pencils : 0 ∈ defects → ∃ rays : List (List Nat), rays.length = 57 ∧
    total rays (fun r => total r bad) = total defects bad ∧
    ∀ r ∈ rays, r.length=7 ∧ r.sum=L ∧ ∀ x ∈ r, x ∈ defects

theorem gap30 {L : Nat} (c : Census30 L) (pos : 0<L) : 210 ≤ L := by
  by_cases lo : L<210
  · obtain ⟨ds,n,s,q,h,r⟩ := c
    have v : ∀ d ∈ ds, d=0 ∨ 30≤d := by
      intro d hd
      by_cases z : d=0
      · exact .inl z
      · exact .inr (h d hd z)
    have z : 0 ∈ ds := by
      by_cases t : 0 ∈ ds
      · exact t
      have u := lower ds id 30 (by
        intro d hd
        exact (v d hd).resolve_left (by intro e;subst d; contradiction))
      omega
    obtain ⟨rays,nr,eq,prop⟩ := r z
    have count := bad30 rays L nr lo (by
      intro a ha
      obtain ⟨l,b,d⟩ := prop a ha
      exact ⟨l,b,fun x hx => v x (d x hx)⟩)
    rw [eq] at count
    have u := mono ds (fun x => 30 * id x + 0) (fun x => x*x) (by
      intro x hx
      rcases v x hx with rfl | hy
      · simp
      · exact Nat.mul_le_mul_right x hy)
    rw [linear,s,q] at u
    have t := mono ds (fun x => 50 * id x + 0) (fun x => x*x + (625*bad x+0))
      (fun x _ => squareLine x)
    rw [linear,plus,linear,s,q] at t
    have a := scalar30 ⟨L,lo⟩ pos
    exfalso; apply a <;> simp only <;> omega
  omega

theorem planeCount30 (P L : Nat) (n : P+L=400) (c : Census30 L) :
    P = 400 ∨ P ≤ 190 := by
  by_cases k : L=0
  · omega
  have h := gap30 c (by omega)
  omega

end Gap

namespace Zero
open Gap
theorem support : ∀ L : Fin 216, 210≤L.val →
    8*L.val*L.val+49*L.val+961*394 < 62*(57*L.val) := by decide +kernel
theorem excess (L q : Nat) (a : 210≤L) (b : L≤215)
    (p : 1710+q=8*L) : (L=214 ∧ q=2) ∨ (L=215 ∧ q=10) := by omega
theorem eachLine (L q d : Nat) (l : L=214 ∨ L=215) (sum : q+240=L+7*d) :
    L-212≤q := by omega
theorem noEmpty (L q : Nat) (a : 210≤L) (b : L≤215)
    (p : 1710+q=8*L) (h : 57*(L-212)≤8*q) : False := by
  rcases excess L q a b p with v|v <;>omega
theorem zeroCount (r L : Nat) (small : r≤5) (hi : L≤215)
    (all : 400≤57*r+L) : r=4 ∨ r=5 := by omega
theorem atMostThree (L k : Nat) (lower : 210≤L) (h : L≤49*(8-k)) :
    k≤3 := by omega
theorem pairExists (p t : Nat) (r : 6=p+3*t ∨ 10=p+3*t) (one : t≤1 ∨ 10=p+3*t) :
    0<p := by omega
theorem large (L : Nat) (lower : 210≤L) (upper : L≤215)
    (h : L≤180+6*(L-210)) : False := by omega
theorem repeated (e : Nat) (r : 15+e≤57) : e-30≤12 := by omega
theorem quadrangle (L s : Nat) (lower : 210≤L) (upper : L≤215)
    (plane : 1590+s=8*L) (cost : 6*(L-180)≤s+3*12) :
    False := by omega
theorem globalBound (P L : Nat) (eq : P+L=400) (c : Census30 L)
    (empty : 210≤L → L≤215 → False) : P=400 ∨ P≤184 := by
  by_cases h : L=0
  · omega
  have p := gap30 c (by omega)
  by_cases u : L≤215
  · exact (empty p u).elim
  omega
#print axioms support
#print axioms noEmpty
#print axioms eachLine
#print axioms zeroCount
#print axioms atMostThree
#print axioms pairExists
#print axioms large
#print axioms repeated
#print axioms quadrangle
#print axioms globalBound
end Zero
