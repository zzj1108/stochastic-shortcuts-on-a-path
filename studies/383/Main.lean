import Std
namespace Study383

theorem cost (b m e : Nat) (lo : 2≤b) (hi : b<m) (big : 47≤m)
    (pair : b=2 → m*(m-2)≤e) (line : 3≤b → b+(m-b)*(b-1)≤e) :
    2*m≤e+3 := by
  by_cases h : b=2
  · have p : m*2≤m*(m-2) := Nat.mul_le_mul_left m (by omega)
    have := pair h
    omega
  · have l := line (by omega)
    have a : 3≤b := by omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 3+u+1≤m by omega)
    rw [show 3+u+1+v-(3+u)=1+v by omega, show 3+u-1=2+u by omega] at l
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at l
    omega

theorem force (s i m e : Nat) (small : s≤101) (bfs : 1+i*i≤s)
    (deg : i+m=57) (cap : e+i+1≤s)
    (split : 47≤m → 2*m≤e+3) : False := by
  have lo : 47≤m := by
    apply Nat.le_of_not_gt
    intro g
    have : 11*11≤i*i := Nat.mul_le_mul (by omega) (by omega)
    omega
  have := split lo
  omega

theorem peel (P : Nat → Prop) (base : P 0)
    (step : ∀ k, k+1≤101 → P k → P (k+1)) (s : Nat) (small : s≤101) : P s := by
  induction s with
  | zero => exact base
  | succ k ih => exact step k small (ih (by omega))

-- audit
#print axioms cost
#print axioms force
#print axioms peel
end Study383
