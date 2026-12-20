import Std
namespace Exchange
theorem collision {L D T : Type} (d : L → D) (t : L → T)
    (uniq : ∀ a b, d a=d b → t a=t b → a=b)
    (a b : L) (ne : a≠b) (par : d a=d b) (meet : t a=t b) :
    False := ne (uniq a b par meet)
theorem orient (P Q : Nat) (p' : P=400) (q' : Q=1) : P≠Q := by omega
theorem classes (g r f : Nat)
    (allowed : (g=1 ∧ f=0) ∨ (g=5 ∧ f=0) ∨ (g=7 ∧ f=1) ∨
      (g=19 ∧ f=1) ∨ (g=25 ∧ f=0))
    (eqn : 400=f+r*g) :
    (2*(r+f)=800 ∨ 2*(r+f)=160 ∨ 2*(r+f)=116 ∨
     2*(r+f)=44 ∨ 2*(r+f)=32) ∧ 32≤2*(r+f) := by
  rcases allowed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
#print axioms collision
#print axioms orient
#print axioms classes
end Exchange
