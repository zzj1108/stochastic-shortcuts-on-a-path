import Std
namespace Study444

theorem noRepeat {α : Type} (R : α → α → Prop)
    (a b x w : α) (unique : ∀ j k, R a j → R b j → R a k → R b k → j=k)
    (h : R a x) (i : R b x) (j : R a w) (d : x≠w) : ¬ R b w :=
  fun e => d (unique x w h i j e)
theorem localCount (p b s : Nat) (a : 2*p+b=56+s) : 56≤2*p+b ∧
    (b≤55 → 1≤p) := by omega
theorem slack (P Q R : Nat) (e : 60*P=Q+R) : (Q+59)/60≤P ∧ (60*P=Q ↔ R=0) := by omega

-- audit
#print axioms noRepeat
#print axioms localCount
#print axioms slack
end Study444
