import Extension
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Block
open Shortcuts Path
variable {n s r : ℕ}

def outside (s r z : ℕ) := z≤s ∨ s+6*r≤z
def clear (s r : ℕ) (e : Chord n) := outside s r e.1.val ∧ outside s r e.2.val

private theorem four (r a b c d : ℕ) :
    ∃ s, s+6*r≤30*r ∧ outside s r a ∧ outside s r b ∧ outside s r c ∧ outside s r d := by
  by_contra! h
  have z₀ := h 0 (by omega)
  have z₁ := h (6*r) (by omega)
  have z₂ := h (12*r) (by omega)
  have z₃ := h (18*r) (by omega)
  have z₄ := h (24*r) (by omega)
  clear h
  unfold outside at *
  omega

theorem vacant (f g : Chord n) (h : 30*r≤n) :
    ∃ s, s+6*r≤n ∧ clear s r f ∧ clear s r g := by
  obtain ⟨k,w,a,b,c,d⟩ := four r f.1.val f.2.val g.1.val g.2.val
  exact ⟨k,w.trans h,⟨a,b⟩,c,d⟩

def height (s r z : ℕ) := min (z-s) (s+6*r-z)

theorem lower (es : Net n) (h : ∀ e∈es, clear s r e) (i j : ℕ) :
    height s r j ≤ height s r i + dist es i j := by
  induction es generalizing i j with
  | nil => simp only [dist,height];omega
  | cons a es ih =>
    have empty := h a (by simp)
    have t : ∀ e∈es, clear s r e := fun e he=>h e (List.mem_cons_of_mem _ he)
    have u : height s r a.1.val=0 ∧ height s r a.2.val=0 := by
      unfold height;unfold clear outside at empty;omega
    have v := ih t i j;have m := ih t a.1.val j;have l := ih t a.2.val j
    simp only [dist];omega

theorem direct (es : Net n) (i j : ℕ) : dist es i j ≤ i-j+(j-i) := by
  cases es with
  | nil => exact le_rfl
  | cons e es =>
    have h := direct es i j
    simp only [dist];omega

theorem add_each (f : ℕ → ℕ) (a m : ℕ) :
    agg m (fun i => f i+a)=agg m f+m*a := by
  induction m with
  | zero => simp [agg]
  | succ m ih => rw [agg_next,ih,agg_next,Nat.succ_mul];omega

theorem rectangle {f g : ℕ → ℕ} {a m c : ℕ} (k : a+r≤m) (h : ∀ i, i<m → f i≤g i)
    (p : ∀ i, a≤i → i<a+r → f i+c≤g i) :
    agg m f+r*c≤agg m g := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le k
  have pre : agg a f≤agg a g := agg_le (fun i hi=>h i (by omega))
  have mid : agg r (fun i=>f (a+i))+r*c≤agg r (fun i=>g (a+i)) := by
    rw [←add_each]
    exact agg_le (fun i hi=>p _ (by omega) (by omega))
  have post : agg b (fun i=>f (a+r+i))≤agg b (fun i=>g (a+r+i)) :=
    agg_le (fun i hi=>h _ (by omega))
  rw [Tail.add f (a+r) b,Tail.add g (a+r) b,Tail.add f a r,Tail.add g a r]
  omega

def pairs (n : ℕ) := agg n (fun j=>j)
theorem pairs_count (n : ℕ) : 2*pairs n+n=n^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pairs at *;rw [agg_next];nlinarith

theorem plus (f : ℕ → ℕ) (a m : ℕ) :
    agg m (fun j=>f j+j*a) = agg m f + pairs m*a := by
  induction m with
  | zero => simp [pairs,agg]
  | succ m ih =>
    unfold pairs at *;rw [agg_next,ih,agg_next,agg_next];ring

def excess (e : Chord n) := e.2.val-e.1.val-1

private theorem around (es : Net n) (i j a b : Fin n) :
    dist es i.val j.val ≤ dist es i.val a.val + pathDist a b + dist es b.val j.val := by
  have w := (shortest es i a).1
  have z := (pathAttains a b).mapEdges (sublinks (es:=[]) (fs:=es) (by simp))
  exact (shortest es i j).2 _ ((w.join z).join (shortest es b j).1)

theorem small (es : Net n) (e : Chord n) (v : admissible e) :
    saving (e::es) ≤ saving es + pairs n*excess e := by
  unfold saving
  rw [←plus]
  apply agg_le;intro j hj
  rw [←add_each]
  apply agg_le;intro i hi
  have u := around es ⟨i,hi.trans hj⟩ ⟨j,hj⟩ e.1 e.2
  have w := around es ⟨i,hi.trans hj⟩ ⟨j,hj⟩ e.2 e.1
  simp only [pathDist] at u w
  unfold admissible at v
  simp only [dist,excess]
  omega

def chord (s r : ℕ) (h : s+6*r≤n) (p : 0<r) : Chord n :=
  (⟨s+r-1,by omega⟩,⟨s+2*r,by omega⟩)

theorem large (es : Net n) (c : ∀ e∈es, clear s r e) (h : s+6*r≤n) (p : 0<r) :
    saving es+r^3≤saving (chord s r h p::es) := by
  unfold saving
  rw [show r^3=r*(r*r) by ring]
  apply rectangle (a:=s+2*r) (by omega)
  · intro j _
    apply agg_le;intro i _
    simp only [dist];omega
  intro j hj uj
  apply rectangle (a:=s) (by omega)
  · intro i _;simp only [dist];omega
  intro i hi ui
  have l := lower es c i j
  unfold height at l
  have u := direct es i (s+r-1)
  have t := direct es (s+2*r) j
  simp only [chord,dist];omega

#print axioms small
#print axioms large
end Block
end Reentry
