import Std
namespace Study384

theorem tangent (x k : Nat) : 2*k*x ≤ x*(x-1)+k*(k+1) := by
  cases x with
  | zero => simp
  | succ x =>
    rw [Nat.succ_sub_one, Nat.mul_assoc 2, Nat.two_mul]
    by_cases h : k≤x
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,
        Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      omega
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show x+1≤k by omega)
      simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,
        Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      omega

theorem cover (a b d : Nat) (p : 57≤a+d) (q : d≤b) : 29≤a ∨ 29≤b := by omega

theorem floorBound (s : Nat) (lb : 102≤s) (ub : s≤112) :
    13324+6500+s*(s-1)≤288*s+s*(112-s) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lb
  have : k≤10 := by omega
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | _+11 => omega

theorem separation (s w e a b u v : Nat) (lo : 102≤s) (hi : s≤112)
    (inner : s*(112-s)≤e) (mom : u+v+e=s*(s-1))
    (deg : a+b=57*s) (mass : 29*s≤a)
    (one : 8*a≤u+20*w) (two : 2*b+2*w≤v+6500) : 741≤w := by
  have := floorBound s lo hi
  omega

-- audit
#print axioms tangent
#print axioms cover
#print axioms floorBound
#print axioms separation
end Study384
