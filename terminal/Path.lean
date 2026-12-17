import Budget
import Shortcuts
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Path
open Shortcuts
variable {n : ℕ}
abbrev Net (n : ℕ) := List (Chord n)

def links : Net n → Fin n → Fin n → Prop
  | [] => PathAdj
  | e::es => addEdge (links es) e.1 e.2

def dist : Net n → ℕ → ℕ → ℕ
  | [] => fun i j => i-j+(j-i)
  | e::es => fun i j =>
    let d := dist es
    min (d i j) (min (d i e.1.val+1+d e.2.val j) (d i e.2.val+1+d e.1.val j))

theorem exact_dist (es : Net n) :
    ExactMetric (links es) (fun i j => dist es i.val j.val) := by
  induction es with
  | nil => exact pathExact n
  | cons e es ih => exact insertExact ih e.1 e.2

theorem shortest (es : Net n) (i j : Fin n) :
    Walk (links es) i j (dist es i.val j.val) ∧
    ∀ k, Walk (links es) i j k → dist es i.val j.val ≤ k :=
  (exact_dist es).shortest i j

theorem positive (es : Net n) {i j : ℕ} (h : i<j) (_k : j<n) :
    1≤dist es i j := by
  induction es with
  | nil => simp only [dist]; omega
  | cons a es ih => simp only [dist]; omega

theorem member (e : Chord n) (es : Net n) (h : e∈es) :
    links es e.1 e.2 ∧ links es e.2 e.1 := by
  induction es with
  | nil => simp at h
  | cons f es ih =>
    rcases List.mem_cons.mp h with eq|m
    · subst f; exact ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨Or.inl (ih m).1,Or.inl (ih m).2⟩

theorem sublinks {es fs : Net n} (h : ∀ e∈es, e∈fs) :
    ∀ i j, links es i j → links fs i j := by
  induction es with
  | nil =>
    intro i j e
    clear h
    induction fs with
    | nil => exact e
    | cons f fs ih => exact Or.inl ih
  | cons e es ih =>
    have p := member e fs (h e (by simp))
    intro i j d
    rcases d with d | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ih (fun a m => h a (List.mem_cons_of_mem _ m)) i j d
    · exact p.1
    · exact p.2

def agg (k : ℕ) (f : ℕ → ℕ) := ((List.range k).map f).sum
theorem agg_next (k : ℕ) (f : ℕ → ℕ) : agg (k+1) f = agg k f + f k := by
  simp [agg,List.range_succ]
theorem agg_le {k : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i<k → f i ≤ g i) : agg k f ≤ agg k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [agg_next,agg_next]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h k (by omega))

def saving (es : Net n) := agg n fun j => agg j fun i => j-i-dist es i j
def capacity (n : ℕ) := agg n fun j => agg j fun i => j-i-1

theorem saved_le (es : Net n) : saving es ≤ capacity n := by
  apply agg_le;intro j hj;apply agg_le;intro i hi
  exact Nat.sub_le_sub_left (positive es hi hj) _

theorem mono {es fs : Net n} (h : ∀ e∈es, e∈fs) : saving es≤saving fs := by
  apply agg_le;intro j hj;apply agg_le;intro i hi
  have z := (shortest es ⟨i,hi.trans hj⟩ ⟨j,hj⟩).1
  have d := (shortest fs ⟨i,hi.trans hj⟩ ⟨j,hj⟩).2 _ (z.mapEdges (sublinks h))
  exact Nat.sub_le_sub_left d _

theorem row (a b : ℕ) (h : b≤a) :
    2*agg b (fun i=>a-i-1)+b*(b+1)=2*a*b := by
  induction b with
  | zero => simp [agg]
  | succ b ih =>
    rw [agg_next]
    have s := ih (by omega)
    have d : a-b-1+b+1=a := by omega
    nlinarith only [s,d]

theorem cubic (n : ℕ) : 6*capacity n+3*n^2=n^3+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold capacity at *
    rw [agg_next]
    nlinarith only [ih,row n n le_rfl]

def triple (e f g : Chord n) : Profile :=
  ⟨saving [e]+saving [f]+saving [g],
   saving [e,f]+saving [e,g]+saving [f,g],saving [e,f,g]⟩

def admissible (e : Chord n) := e.1.val+1<e.2.val
def legal (e f g : Chord n) :=
  admissible e ∧ admissible f ∧ admissible g ∧ e≠f ∧ f≠g ∧ e≠g
def feasible (n : ℕ) (v : Profile) := ∃ e f g : Chord n, legal e f g ∧ triple e f g=v

theorem states (e f g : Chord n) (p : ℝ) :
    (triple e f g).gain p =
    p*(1-p)^2*saving [e]+p*(1-p)^2*saving [f]+p*(1-p)^2*saving [g]+
    p^2*(1-p)*saving [e,f]+p^2*(1-p)*saving [e,g]+p^2*(1-p)*saving [f,g]+
    p^3*saving [e,f,g] := by
  simp only [Profile.gain,triple,Nat.cast_add];ring

theorem valid (v : Profile) (h : feasible n v) : Profile.allowed (capacity n) v := by
  obtain ⟨e,f,g,_,rfl⟩ := h
  have a : saving [e]≤saving [e,f] := mono (by simp)
  have b : saving [f]≤saving [f,g] := mono (by simp)
  have c : saving [g]≤saving [e,g] := mono (by simp)
  have l : saving [e,f]≤saving [e,f,g] := mono (by simp)
  have m : saving [e,g]≤saving [e,f,g] := mono (by simp)
  have r : saving [f,g]≤saving [e,f,g] := mono (by simp)
  exact ⟨by simp only [triple];omega,by simp only [triple];omega,saved_le _⟩

theorem switches {m : ℕ} {w : ℕ → Profile} {x : ℕ → ℝ}
    (s : Changes (feasible n) w x m) : m ≤ 9*capacity n := change_bound valid s

theorem returns {m : ℕ} {v : Profile} {x y : ℕ → ℝ}
    (h : 4≤n) (s : Returns (feasible n) v x y m) : m < 3*capacity n := by
  apply return_bound valid s
  nlinarith only [cubic n,h,Nat.mul_le_mul_left (n^2) h]

end Path
#print axioms Path.shortest
#print axioms Path.states
#print axioms Path.cubic
#print axioms Path.switches
#print axioms Path.returns
end Reentry
