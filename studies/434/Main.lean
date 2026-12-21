import Std
namespace Study434

def score (a b : Nat) : Nat :=
  let v := 57+b
  4*(v*(57-b)+b*(b-a)+2*b)+2*(1+a+b)+(a-1)*(a-2)+(b-1)*(b-2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table : ∀ i j : Fin 20, 1 ≤ i.val → i.val ≤ j.val →
    114+56*(i.val+j.val) ≤ 1249+2*i.val*j.val →
    6*1249+(57+j.val)*(56+j.val) < score i.val j.val := by decide

theorem count (a b n : Nat) (p : 1≤a) (q : a≤b) (t : b≤19)
    (g : 114+56*(a+b) ≤ n+2*a*b)
    (m : score a b ≤ 6*n+(57+b)*(56+b)) : 1250≤n := by
  by_cases h : n≤1249
  · have w : 6*1249+(57+b)*(56+b) < score a b :=
      table ⟨a,by omega⟩ ⟨b,by omega⟩ p q (by change 114+56*(a+b) ≤ 1249+2*a*b; omega)
    omega
  · omega

theorem moments (n H pairs v2 extra edge : Nat)
    (h : 4*H+extra ≤ pairs+6*n) (e : pairs+2*edge ≤ v2) :
    4*H+extra+2*edge ≤ 6*n+v2 := by omega
theorem empty (n : Nat) (h : 58*57 ≤ n+58*57/2) : 1653 ≤ n := by omega

-- audit
#print axioms table
#print axioms count
#print axioms moments
#print axioms empty
end Study434
