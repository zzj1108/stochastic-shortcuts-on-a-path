import Std
namespace Study382

theorem small (w k : Nat) (pos : 1≤k) (bfs : 1+k*k≤w)
    (un : 2*k*(57-k) ≤ w+k*(2*k-1)) (few : w<214) : k=1 := by
  have a : k≤14 := by
    apply Nat.le_of_not_gt
    intro h
    have : 15*15≤k*k := Nat.mul_le_mul (by omega) (by omega)
    omega
  match k with
  | 0 => omega
  | 1 => rfl
  | 2 => simp at un; omega
  | 3 => simp at un; omega
  | 4 => simp at un; omega
  | 5 => simp at un; omega
  | 6 => simp at un; omega
  | 7 => simp at un; omega
  | 8 => simp at un; omega
  | 9 => simp at un; omega
  | 10 => simp at un; omega
  | 11 => simp at un; omega
  | 12 => simp at un; omega
  | 13 => simp at un; omega
  | 14 => simp at un; omega
  | _ + 15 => omega

theorem minimum (w k : Nat) (p : 1≤k) (b : 1+k*k≤w)
    (u : 2*k*(57-k) ≤ w+k*(2*k-1)) (two : k=1 → 2+56+56≤w) :
    114≤w := by
  by_cases h : w<214
  · exact two (small w k p b u h)
  · omega

theorem fixedPair (e d : Nat) (out : 55≤e) (inside : d≤2)
    (move : e≤d) : False := by omega

theorem swapOnly (a b a' b' : Bool) (before : a≠b) (after : a'≠b')
    (moved : (a,b)≠(a',b')) : a'=b ∧ b'=a := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

-- audit
#print axioms small
#print axioms minimum
#print axioms fixedPair
#print axioms swapOnly
end Study382
