import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S756
def charge (a b : Nat) (p : Bool × Nat) : Prop :=
  (if p.1 then a else b) ≤ p.2
theorem collect (a b : Nat) (L : List (Bool × Nat))
    (h : ∀ p ∈ L, charge a b p) :
    (L.filter Prod.fst).length*a+(L.filter (fun p => !p.1)).length*b ≤
    (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have c := h p (by simp)
    have e := ih (fun t r => h t (by simp [r]))
    unfold charge at c
    cases t : p.1 <;> simp [List.filter_cons,t,Nat.add_mul] at c ⊢ <;> omega
theorem eliminate (R k S A B : Nat) (h : S=R+56*k)
    (a : A+B ≤ S) : A+B ≤ R+56*k := by omega
#print axioms collect
#print axioms eliminate
end S756
