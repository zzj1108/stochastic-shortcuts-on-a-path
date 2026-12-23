import Pair609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Order609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Closure607
variable {i k j l α β γ : I}
def Other (i k α : I) := α≠i ∧ α≠k
def Five (i k α β γ : I) := i≠k ∧ Other i k α ∧ Other i k β ∧ Other i k γ ∧
   α≠β ∧ α≠γ ∧ β≠γ
instance (i k α β γ : I) : Decidable (Five i k α β γ) := by unfold Five Other;infer_instance
theorem arrange : ∀ i k : I, i≠k → ∃ α β γ : I, Five i k α β γ := by
  have h : ∀ i k : I, i≠k → ¬(∀ α β γ, ¬Five i k α β γ) := by decide +kernel
  intro i k e
  exact Classical.byContradiction (fun y => h i k e (fun α β γ t => y ⟨α,β,γ,t⟩))
theorem cycle (o : Five i k α β γ) : Five i k β γ α := by
  obtain ⟨d,a,b,c,h,v,w⟩ := o
  exact ⟨d,b,c,a,w,Ne.symm h,Ne.symm v⟩
theorem reorder (o : Five i k α β γ) (f : I → Int) :
    five f=f i+f k+f α+f β+f γ := by
  have cover : ∀ i k α β γ : I, Five i k α β γ →
      ∀ t : I, t=i ∨ t=k ∨ t=α ∨ t=β ∨ t=γ := by decide +kernel
  have m (t : I) : f t=(if t=i then f i else 0)+(if t=k then f k else 0)+
      (if t=α then f α else 0)+(if t=β then f β else 0)+(if t=γ then f γ else 0) := by
    have e := cover _ _ _ _ _ o t
    obtain ⟨h,⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,h7,h8,h9⟩ := o
    rcases e with rfl|rfl|rfl|rfl|rfl <;> simp_all only [↓reduceIte,ne_eq,not_false_eq_true,
      Ne.symm h,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6,
      Ne.symm h7,Ne.symm h8,Ne.symm h9] <;> omega
  have := m 0;have := m 1;have := m 2;have := m 3;have := m 4
  have := unit5 i (f i);have := unit5 k (f k);have := unit5 α (f α)
  have := unit5 β (f β);have := unit5 γ (f γ)
  simp only [five] at *;omega
variable (p : Duo G z z')
include p
theorem unused (o : Five i k α β γ) (h : Row604.active G z z'=2)
    (a : Split (cell G z z' i)) (b : Split (cell G z z' k)) :
    ∃ j, cell G z z' α j=11 := by
  apply intact p α;intro v
  unfold Row604.active at h
  rw [reorder o,present _ _ _ _ a,present _ _ _ _ b,present _ _ _ _ v] at h
  have := indicatorNN G z z' β;have := indicatorNN G z z' γ;omega
theorem splitTen (t : cell G z z' i j=10) : Split (cell G z z' i) := by
  apply Classical.byContradiction;intro h
  obtain ⟨b,v⟩ := intact p i h
  have w := eq11 _ (fun x => (allCell p i x).2.1) (rowSum p i) b v j (by omega)
  rw [w] at t;omega
theorem diff (a : cell G z z' i j=11) (b : cell G z z' k l=11) (d : i≠k) : j≠l := by
  intro e;subst l
  exact d (Q604.separate p.H i k ((Q604.matchRim p i j a).trans (Q604.matchRim p k j b).symm))
theorem away (t : cell G z z' i j=10) (a : cell G z z' α l=11) : l≠j := by
  intro e;subst l
  have v := eq11 (fun t => cell G z z' t j) (fun t => (allCell p t j).2.1) (colSum p j)
    α a i (by dsimp only;omega)
  rw [v] at t;omega
theorem align (o : Five i k α β γ) (h : Row604.active G z z'=2)
    (s : Box G z z' i k j l 10) :
    ∃ A B C : I, Five j l A B C ∧ W z α=W z' A ∧ W z β=W z' B ∧ W z γ=W z' C := by
  have a := splitTen p s.A
  have b := splitTen p s.D
  obtain ⟨u,x⟩ := unused p o h a b
  obtain ⟨v,y⟩ := unused p (cycle o) h a b
  obtain ⟨w,z0⟩ := unused p (cycle (cycle o)) h a b
  obtain ⟨_,_,_,_,d,e,f⟩ := o
  exact ⟨u,v,w,⟨s.col,⟨away p s.A x,away p s.D x⟩,⟨away p s.A y,away p s.D y⟩,
    ⟨away p s.A z0,away p s.D z0⟩,diff p x y d,diff p x z0 e,diff p y z0 f⟩,
    Q604.matchRim p _ _ x,Q604.matchRim p _ _ y,Q604.matchRim p _ _ z0⟩

-- print checks
#print axioms arrange
#print axioms cycle
#print axioms reorder
#print axioms unused
#print axioms splitTen
#print axioms diff
#print axioms away
#print axioms align
end Order609
