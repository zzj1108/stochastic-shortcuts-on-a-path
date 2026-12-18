import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
abbrev Edge := ℝ × ℝ
abbrev D := ℝ → ℝ → ℝ

structure Pseudo (d : D) : Prop where
  zero : ∀ x, d x x=0
  pos : ∀ x y, 0≤d x y
  sym : ∀ x y, d x y=d y x
  tri : ∀ x y z, d x z≤d x y+d y z

def base : D := fun x y=>|x-y|
def ins (d : D) (w : ℝ) (a b : ℝ) : D := fun x y =>
  min (d x y) (min (d x a+w+d b y) (d x b+w+d a y))

theorem initial : Pseudo base :=
  ⟨by simp [base],fun _ _=>abs_nonneg _,fun x y=>abs_sub_comm x y,
    fun x y z=>abs_sub_le x y z⟩

variable {d f : D} {a b w : ℝ}

theorem keep (d : D) (w a b x y : ℝ) : ins d w a b x y≤d x y := min_le_left _ _
theorem via (d : D) (w a b x y : ℝ) : ins d w a b x y≤d x a+w+d b y :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem back (d : D) (w a b x y : ℝ) : ins d w a b x y≤d x b+w+d a y :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem inserted (h : Pseudo d) (u : 0≤w) (a b : ℝ) : Pseudo (ins d w a b) := by
  have p (x y : ℝ) : 0≤ins d w a b x y :=
    le_min (h.pos x y) (le_min (add_nonneg (add_nonneg (h.pos _ _) u) (h.pos _ _))
      (add_nonneg (add_nonneg (h.pos _ _) u) (h.pos _ _)))
  constructor
  · intro x;exact le_antisymm ((keep _ _ _ _ _ _).trans_eq (h.zero x)) (p x x)
  · exact p
  · intro x y
    unfold ins
    rw [h.sym x y,h.sym x a,h.sym x b,h.sym b y,h.sym a y]
    simp only [add_comm,add_left_comm,add_assoc,min_comm,min_left_comm,min_assoc]
  · intro x y z
    have L := keep d w a b x z
    have A := via d w a b x z
    have B := back d w a b x z
    have T (i j : ℝ) := h.tri i y j
    have N := h.pos a y
    have M := h.pos b y
    have J := h.pos y a
    have K := h.pos y b
    have cut (i j : ℝ) : ins d w a b i j=d i j ∨
        ins d w a b i j=d i a+w+d b j ∨ ins d w a b i j=d i b+w+d a j := by
      unfold ins;rcases min_choice (d i j) (min (d i a+w+d b j) (d i b+w+d a j)) with e|e
      · exact Or.inl e
      · rw [e];exact Or.inr (min_choice _ _)
    rcases cut x y with e|e|e <;> rcases cut y z with g|g|g <;>
      rw [e,g] <;> linarith only [L,A,B,u,T x z,T x a,T x b,T a z,T b z,h.tri x a z,h.tri x b z,N,M,J,K]

theorem toll (h : Pseudo d) (a b : ℝ) (w : ℝ) : ins d w a b a b ≤ w := by
  simpa only [h.zero,zero_add,add_zero] using via d w a b a b

theorem penalty (h : Pseudo d) {e : ℝ} (g : 0≤e) (r : d a b≤w+e) (x y : ℝ) :
    d x y ≤ ins d w a b x y+e := by
  rw [← sub_le_iff_le_add]
  apply le_min (by linarith)
  exact le_min (by linarith [h.tri x a y,h.tri a b y])
    (by linarith [h.tri x b y,h.tri b a y,h.sym a b])

theorem largest (p : Pseudo f) (l : ∀ x y,f x y≤d x y) (u : f a b≤w) (x y : ℝ) :
    f x y≤ins d w a b x y := by
  apply le_min (l x y)
  exact le_min (by linarith [l x a,l b y,p.tri x a y,p.tri a b y])
    (by linarith [l x b,l a y,p.tri x b y,p.tri b a y,p.sym a b])

variable {ι : Type}
def metric (u : ι → Edge) (w : ℝ) : List ι → D
  | [] => base
  | i::s => ins (metric u w s) w (u i).1 (u i).2

theorem good (u : ι → Edge) (s : List ι) (h : 0≤w) : Pseudo (metric u w s) := by
  induction s with
  | nil => exact initial
  | cons i s ih => exact inserted ih h _ _

theorem direct (u : ι → Edge) (w : ℝ) (s : List ι) (x y : ℝ) :
    metric u w s x y ≤ |x-y| := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih => exact (keep _ _ _ _ _ _).trans ih

theorem uses (u : ι → Edge) (h : 0≤w) (s : List ι) (i : ι) (g : i∈s) :
    metric u w s (u i).1 (u i).2≤w := by
  induction s with
  | nil => simp at g
  | cons j s ih =>
    rcases List.mem_cons.mp g with eq|z
    · subst j;exact toll (good _ _ h) _ _ _
    · exact (keep _ _ _ _ _ _).trans (ih z)

theorem maximal (u : ι → Edge) (s : List ι)
    (p : Pseudo f) (l : ∀ x y, f x y≤|x-y|) (g : ∀ i∈s, f (u i).1 (u i).2≤w)
    (x y : ℝ) : f x y≤metric u w s x y := by
  induction s generalizing x y with
  | nil => exact l x y
  | cons i s ih =>
    exact largest p (ih (fun j hj=>g j (List.mem_cons_of_mem _ hj)))
      (g i (List.mem_cons_self ..)) x y

/-- Pay each violated shortcut constraint at most once. -/
theorem repair (u : ι → Edge) (s : List ι) (h : 0≤w) {e : ℝ} (r : 0≤e)
    (p : Pseudo f) (g : ∀ i∈s, f (u i).1 (u i).2≤w+e) :
    ∃ d : D, Pseudo d ∧ (∀ x y,d x y≤f x y) ∧
      (∀ i∈s,d (u i).1 (u i).2≤w) ∧ ∀ x y, f x y≤d x y+s.length*e := by
  induction s with
  | nil => exact ⟨f,p,fun _ _=>le_rfl,by simp,by simp⟩
  | cons i s ih =>
    obtain ⟨d,m,t,q,z⟩ := ih (fun j hj=>g j (List.mem_cons_of_mem _ hj))
    let a := (u i).1
    let b := (u i).2
    refine ⟨ins d w a b,inserted m h a b,fun x y=>(keep _ _ _ _ _ _).trans (t x y),?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with eq|u'
      · subst j;exact toll m _ _ _
      · exact (keep _ _ _ _ _ _).trans (q j u')
    · intro x y
      have l : d a b≤w+e := (t a b).trans (g i (List.mem_cons_self ..))
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [z x y,penalty m r l x y]

theorem defect (u : ι → Edge) (s : List ι) (h : 0≤w) {e : ℝ} (r : 0≤e)
    (p : Pseudo f) (l : ∀ x y, f x y≤|x-y|) (g : ∀ i∈s, f (u i).1 (u i).2≤w+e)
    (x y : ℝ) : f x y≤metric u w s x y+s.length*e := by
  obtain ⟨d,m,t,q,z⟩ := repair u s h r p g
  exact (z x y).trans (add_le_add_right (maximal u s m (fun i j=>(t i j).trans (l i j)) q x y) _)
#print axioms defect
end
end LimitPath
