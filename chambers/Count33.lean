import Relabel33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

abbrev Stab {α : Type} (p : Fin 3 → α) := {σ : Label18 // p ∘ σ = p}
def shape (l r : Bool) (i : Fin 3) : ℕ :=
  if i=0 then (if l then 1 else 0) else if i=1 then (if r then 1 else 2) else 1

theorem small_count (l r : Bool) :
    Nat.card (Stab (shape l r))=if l && r then 6 else if l || r then 2 else 1 := by
  rw [Nat.card_eq_fintype_card]
  cases l <;> cases r <;> decide +kernel

variable {p : Rate}
def low (p : Rate) : Bool := decide (p 0=p 2)
def high (p : Rate) : Bool := decide (p 2=p 1)

theorem encoding (k : Sorted p) (i j : Fin 3) :
    (p i=p j ↔ shape (low p) (high p) i = shape (low p) (high p) j) := by
  have f : (low p=true) ↔ p 0=p 2 := by simp [low]
  have g : (high p=true) ↔ p 2=p 1 := by simp [high]
  have e : p 0=p 1 ↔ (low p=true ∧ high p=true) := by
    rw [f,g]
    constructor
    · intro j;constructor <;> linarith [k.1,k.2]
    · rintro ⟨a,b⟩;exact a.trans b
  have i₁ := (eq_comm (a:=p 2) (b:=p 0)).trans f.symm
  have i₂ := (eq_comm (a:=p 1) (b:=p 2)).trans g.symm
  have i₃ := (eq_comm (a:=p 1) (b:=p 0)).trans e
  rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
    rcases cover3 0 1 2 j (by unfold Order3;decide) with rfl|rfl|rfl <;>
    simp only [i₁,i₂,i₃,e,←f,←g,shape] <;> cases low p <;> cases high p <;> decide

theorem count_stab (k : Sorted p) :
    Nat.card (Stab p)=if low p && high p then 6 else if low p || high p then 2 else 1 := by
  let c:=shape (low p) (high p)
  have e (σ : Label18) : (p ∘ σ=p) ↔ (c ∘ σ=c) := by
    constructor
    · intro h;funext i;exact (encoding k _ _).mp (congrFun h i)
    · intro h;funext i;exact (encoding k _ _).mpr (congrFun h i)
  let f : Stab p ≃ Stab c := Equiv.subtypeEquiv (Equiv.refl Label18) e
  exact (Nat.card_congr f).trans (small_count _ _)

#print axioms count_stab
end Split33
end
end LimitPath
