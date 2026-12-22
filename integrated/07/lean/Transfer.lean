import Std
set_option autoImplicit false
namespace Transport
-- List summation and Kronecker lemmas reused from the source of Paper 241.
variable {V W : Type}
def S (l : List V) (f : V → Int) := (l.map f).sum
theorem add (l : List V) (f g : V → Int) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem sub (l : List V) (f g : V → Int) :
    S l (fun i => f i - g i) = S l f - S l g := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem scale (l : List V) (a : Int) (f : V → Int) :
    S l (fun i => a * f i) = a * S l f := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; rw [Int.mul_add,ih]
theorem right (l : List V) (f : V → Int) (a : Int) :
    S l (fun i => f i * a) = S l f * a := by
  simp only [Int.mul_comm _ a,scale]
theorem swap (l : List V) (r : List W) (f : V → W → Int) :
    S l (fun i => S r (f i)) = S r (fun j => S l (fun i => f i j)) := by
  induction l with
  | nil =>
    have h : S r (fun _ => 0) = 0 := by
      induction r with
      | nil => rfl
      | cons i r ih => simpa [S] using ih
    exact h.symm
  | cons i l ih =>
    change S r (f i) + S l (fun i => S r (f i)) =
      S r (fun j => f i j + S l (fun i => f i j))
    rw [add, ih]
theorem constant (l : List V) (a : Int) : S l (fun _ => a) = (l.length:Int)*a := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    change a+S l (fun _ => a) = _
    rw [ih,List.length_cons,Int.natCast_add,Int.add_mul]; simp [Int.add_comm]
open scoped Classical
noncomputable section
def eqI (i j : V) : Int := if i=j then 1 else 0
structure Universe (V : Type) where
  ls : List V
  all : ∀ i, i ∈ ls
  distinct : ls.Nodup
theorem deltaAux (l : List V) (n : l.Nodup) (x : V) (f : V → Int) :
    S l (fun i => eqI x i * f i) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    change eqI x i*f i + S l (fun j => eqI x j*f j) = _
    rw [ih b]
    by_cases e : x=i
    · subst x; simp [eqI,a]
    · simp [eqI,e]
theorem delta (u : Universe V) (i : V) (f : V → Int) :
    S u.ls (fun j => eqI i j * f j) = f i := by
  simpa [u.all i] using deltaAux u.ls u.distinct i f

variable {P L D : Type}
def H (R : D → P → Int) (i : D) (x : P) := 8 * R i x - 1

-- Quantities that come from the incidence geometry in the cited earlier papers.
structure Inc (p : Universe P) (l : Universe L) (B : P → L → Int)
    (C : D → L → Int) (R : D → P → Int) : Prop where
  card : p.ls.length = 400
  rows : ∀ i, S p.ls (R i) = 57
  planes : ∀ i j, S p.ls (fun x => R i x * R j x) = 49 * eqI i j + 8
  points : ∀ x y, S l.ls (fun k => B x k * B y k) = 56 * eqI x y + 1
  lines : ∀ k, S p.ls (fun x => B x k) = 8
  through : ∀ x, S l.ls (B x) = 57
  flag : ∀ i k, S p.ls (fun x => R i x * B x k) = 7 * C i k + 1
  binary : ∀ i x, R i x = 0 ∨ R i x = 1

variable {p : Universe P} {l : Universe L}
variable {B : P → L → Int} {C : D → L → Int} {R : D → P → Int}

theorem annihilator (u : Inc p l B C R) (v : P → Int)
    (h : ∀ k, S p.ls (fun x => v x * B x k) = 0) (x : P) : v x = 0 := by
  have t := swap l.ls p.ls (fun k y => B x k * B y k * v y)
  have h0 (k : L) : S p.ls (fun y => B x k * B y k * v y) = 0 := by
    simp only [Int.mul_assoc,Int.mul_comm (B _ k) (v _),scale,h,Int.mul_zero]
  simp only [h0,constant,Int.mul_zero,right,u.points] at t
  simp only [Int.add_mul,Int.one_mul,
    Int.mul_assoc,add,scale,delta] at t
  have s := swap l.ls p.ls (fun k y => v y * B y k)
  simp only [h,constant,Int.mul_zero,scale,u.through,right] at s
  omega

theorem identity (u : Inc p l B C R) (i : D) (k : L) :
    S p.ls (fun x => H R i x * B x k) = 56 * C i k := by
  simp only [H,Int.sub_mul,Int.one_mul,Int.mul_assoc,sub,scale,u.flag,u.lines]
  omega

theorem gram (u : Inc p l B C R) (i j : D) :
    S p.ls (fun x => H R i x * H R j x) = 3136 * eqI i j := by
  have h (x : P) : H R i x * H R j x =
      64*(R i x * R j x) - 8*R i x - 8*R j x + 1 := by
    rcases u.binary i x with a|a <;> rcases u.binary j x with b|b <;> simp [H,a,b]
  simp only [h,add,sub,scale,u.planes,u.rows,constant,u.card]
  omega

theorem unique (u : Inc p l B C R) (X : D → P → Int) (d : Int)
    (f : ∀ i k, S p.ls (fun x => X i x * B x k) = d * C i k) (i : D) (x : P) :
    56 * X i x = d * H R i x := by
  apply Int.sub_eq_zero.mp
  apply annihilator u (fun y => 56 * X i y - d * H R i y) _ x
  intro k
  simp only [Int.sub_mul,Int.mul_assoc,sub,scale,f,identity u]
  rw [Int.mul_left_comm,Int.sub_self]

theorem fixes (u : Inc p l B C R) (i : D) :
    S p.ls (H R i) = 56 := by
  change S p.ls (fun x => 8 * R i x - 1) = 56
  simp only [sub,scale,u.rows,constant,u.card]
  decide

theorem denominator (u : Inc p l B C R) (X : D → P → Int) (d : Int)
    (f : ∀ i k, S p.ls (fun x => X i x * B x k) = d * C i k) (i : D) : 56 ∣ d := by
  have zero : ∃ x, R i x = 0 := by
    apply Classical.byContradiction
    intro hn
    have ones : R i = fun _ => 1 := by
      funext x
      exact (u.binary i x).resolve_left (fun h => hn ⟨x,h⟩)
    have t := u.rows i
    rw [ones,constant,u.card] at t
    contradiction
  obtain ⟨x,hx⟩ := zero
  have e := unique u X d f i x
  simp [H,hx] at e
  exact ⟨-X i x,by omega⟩

theorem reduce (v : P → Int) (z : S p.ls v = 0) (i : D) :
    S p.ls (fun x => H R i x * v x) = 8 * S p.ls (fun x => R i x * v x) := by
  simp only [H,Int.sub_mul,Int.mul_assoc,Int.one_mul,sub,scale,z,Int.sub_zero]

#print axioms annihilator
#print axioms identity
#print axioms gram
#print axioms unique
#print axioms fixes
#print axioms denominator
#print axioms reduce
end
end Transport
