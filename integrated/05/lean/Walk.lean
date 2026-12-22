import Std
namespace Paths
variable {V : Type}
def S (l : List V) (f : V → Int) := (l.map f).sum
theorem add (l : List V) (f g : V → Int) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons a t ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem sub (l : List V) (f g : V → Int) :
    S l (fun x => f x - g x) = S l f - S l g := by
  induction l with
  | nil => simp [S]
  | cons a t ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem scale (l : List V) (a : Int) (f : V → Int) :
    S l (fun x => a * f x) = a * S l f := by
  induction l with
  | nil => simp [S]
  | cons u t ih =>
    simp only [S,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]
theorem fixed (l : List V) (a : Int) : S l (fun _ => a) = l.length * a := by
  induction l with
  | nil => simp [S]
  | cons u t ih =>
    simp only [S,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega
theorem mono (l : List V) {f g : V → Int} (h : ∀ x, f x ≤ g x) : S l f ≤ S l g := by
  induction l with
  | nil => simp [S]
  | cons x t ih => simp only [S,List.map_cons,List.sum_cons] at *; have := h x; omega
theorem swap (l m : List V) (f : V → V → Int) :
    S l (fun x => S m (f x)) = S m (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil => change (0:Int)=S m (fun _ => 0); rw [fixed,Int.mul_zero]
  | cons x t ih =>
    have e : ∀ y, S (x::t) (fun z => f z y) = f x y + S t (fun z => f z y) :=
      fun _ => rfl
    simp only [e,add]
    change S m (f x)+S t (fun z => S m (f z)) = _
    rw [ih]
variable [DecidableEq V]
structure Graph (V : Type) [DecidableEq V] where
  vs : List V
  nodup : vs.Nodup
  all : ∀ x : V, x ∈ vs
  size : vs.length=3250
  a : V → V → Int
  bit : ∀ x y, a x y=0 ∨ a x y=1
  loop : ∀ x, a x x=0
  sym : ∀ x y, a x y=a y x
  deg : ∀ x, S vs (a x)=57
  walk : ∀ x y, S vs (fun z => a x z * a z y) + a x y =
    (if x=y then 56 else 0) + 1
def A (G : Graph V) (f : V → Int) (x : V) := S G.vs (fun y => G.a x y*f y)
def dot (G : Graph V) (f g : V → Int) := S G.vs (fun x => f x*g x)
variable (G : Graph V)
theorem plusA (f g : V → Int) (x : V) :
    A G (fun y => f y+g y) x=A G f x+A G g x := by
  simp only [A,Int.mul_add,add]
theorem minusA (f g : V → Int) (x : V) :
    A G (fun y => f y-g y) x=A G f x-A G g x := by
  simp only [A,Int.mul_sub,sub]
theorem timesA (b : Int) (f : V → Int) (x : V) :
    A G (fun y => b*f y) x=b*A G f x := by
  unfold A
  rw [← scale]
  congr 1
  funext y
  rw [Int.mul_left_comm]
theorem totalA (f : V → Int) : S G.vs (A G f) = 57*S G.vs f := by
  unfold A
  rw [swap G.vs G.vs (fun x y => G.a x y*f y),← scale]
  congr 1
  funext y
  have p (x : V) : G.a x y*f y=f y*G.a y x := by rw [G.sym x y,Int.mul_comm]
  simp only [p,scale,G.deg]
  exact Int.mul_comm _ _
end Paths
open Paths
namespace Study561
variable {V : Type} [DecidableEq V]
theorem point (l : List V) (x : V) (f : V → Int) (h : l.Nodup) :
    S l (fun y => if x=y then f y else 0) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [S]
  | cons y t ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    change (if x=y then f y else 0) + S t _ = _
    rw [ih v]
    by_cases e : x=y
    · subst y; simp [u]
    · simp [e]
theorem linearWalk (G : Graph V) (f : V → Int) (x : V) :
    A G (A G f) x+A G f x=56*f x+S G.vs f := by
  have a : A G (A G f) x = S G.vs (fun y =>
      S G.vs (fun z => G.a x z*G.a z y)*f y) := by
    unfold A
    simp only [← scale]
    rw [swap G.vs G.vs (fun z y => G.a x z * (G.a z y * f y))]
    congr 1
    funext y
    rw [Int.mul_comm,← scale]
    congr 1
    funext z
    rw [← Int.mul_assoc,Int.mul_comm (f y)]
  rw [a]
  unfold A
  rw [← add]
  have e (y : V) : S G.vs (fun z => G.a x z*G.a z y)*f y + G.a x y*f y =
      56*(if x=y then f y else 0)+f y := by
    rw [← Int.add_mul,G.walk]
    split <;> omega
  simp only [e,add,scale,point G.vs x f G.nodup,if_pos (G.all x)]
theorem pairing (G : Graph V) (f g : V → Int) :
    dot G f (A G g) = dot G g (A G f) := by
  unfold dot A
  simp only [← scale]
  rw [swap G.vs G.vs (fun x y => f x*(G.a x y*g y))]
  congr 1
  funext y
  congr 1
  funext x
  rw [G.sym x y,← Int.mul_assoc,Int.mul_comm _ (g y),Int.mul_comm (f x)]
theorem energy (G : Graph V) (f : V → Int) :
    dot G (A G f) (A G f) + dot G f (A G f) =
    56*dot G f f + S G.vs f*S G.vs f := by
  rw [pairing G (A G f) f]
  unfold dot
  rw [← add,← scale,← scale G.vs (S G.vs f),← add]
  congr 1
  funext x
  rw [← Int.mul_add,linearWalk,Int.mul_add,Int.mul_left_comm,Int.mul_comm (f x) (S G.vs f)]

-- audit
#print axioms point
#print axioms linearWalk
#print axioms pairing
#print axioms energy
end Study561
