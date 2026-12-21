import Std
namespace Study378

theorem budget (q m x : Nat) (a : q≤158) (b : m≤111) (c : x≤m) :
    2*(q+x)≤538 := by omega

theorem two (h q : Nat) (c : 2≤h) (d : h≤9)
    (u : h*(57-h)≤q) (small : q≤158) : h=2 := by
  have v : ∀ x : Fin 7, 162≤(x.val+3)*(54-x.val) := by decide
  by_cases g : 3≤h
  · have k := v ⟨h-3,by omega⟩
    simp only at k
    rw [show h-3+3=h by omega,show 54-(h-3)=57-h by omega] at k
    omega
  · omega

theorem expansion (a b c d x y e : Bool) :
    (((a ^^ b) && (y ^^ (e && d))) ^^ ((x ^^ (e && b)) && (c ^^ d))) =
    (((a ^^ b) && y) ^^ (x && (c ^^ d)) ^^ (e && ((a && d) ^^ (b && c)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> cases e <;> decide

theorem smallRank (s d : Nat) (l : 2≤d) (p : d≤2*s)
    (u : 2≤s → d≤2) : d=2 := by
  by_cases k : 2≤s
  · have := u k; omega
  · omega

-- audit
#print axioms budget
#print axioms two
#print axioms expansion
#print axioms smallRank
end Study378
