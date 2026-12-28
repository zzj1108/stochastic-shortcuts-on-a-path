import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S648
theorem exteriorTwins (u q n f : Nat)
    (a : q+n = 57) (b : f ≤ n)
    (c : q + 1 + f + 2*(n-f) ≤ u) : 115 ≤ u+q+f := by omega

theorem twinUnion (u q f i k a b : Nat)
    (x : 58 ≤ a) (y : 58 ≤ b)
    (j : 2*i = a+b+k) (disjoint : q+1+f+i ≤ u)
    (z : 115 ≤ u+q+f) : 348+k ≤ 4*u := by omega

theorem jointExists (r c u : Nat) (h : 58 ≤ r)
    (j : 58 ≤ c) (small : u < 116)
    (disjoint : r+c ≤ u) : False := by omega

theorem smallK : ∀ i : Fin 28, 112 ≤
    (2*i.val+2)*(58-(2*i.val+2)) := by decide +kernel

theorem order (u k : Nat) (active : 0 < k)
    (e : k%2=0) (gap : k*(58-k)+1 ≤ u)
    (twin : 348+k ≤ 4*u) : 102 ≤ u := by
  by_cases h : 58 ≤ k
  · omega
  let i : Fin 28 := ⟨(k-2)/2, by omega⟩
  have j : 2*i.val+2 = k := by dsimp [i]; omega
  have s := smallK i
  rw [j] at s
  omega

theorem cost (u p : Nat) (h : 102 ≤ u)
    (j : 10*u ≤ 10*p) : 102 ≤ p := by omega

theorem rowCost (k t : Nat) (a : 56 ≤ k)
    (b : k ≤ 6*t) : 10 ≤ t := by omega
#print axioms exteriorTwins
#print axioms twinUnion
#print axioms jointExists
#print axioms smallK
#print axioms order
#print axioms cost
#print axioms rowCost
end S648
