import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S720
theorem minimumCost (B k K q d : Nat) (r : k ≤ 28)
    (a : 2*q ≤ K) (b : d ≤ q)
    (p : 1740+K+(30-q)*(k-d) ≤ 2*B+2*k) :
    870 ≤ B ∧ (B=870 → q=k ∧ d=k ∧ K=2*q) := by
  by_cases h : q ≤ 27
  · have t := Nat.mul_le_mul_right (k-d) (show 3 ≤ 30-q by omega)
    omega
  by_cases u : q=28
  · rw [u] at p; omega
  · omega
def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
theorem grid : ∀ w d : Fin 30, 0 < d.val → d.val < w.val →
    let g := 58-w.val
    870 < need g d.val ∨ (g+2)*(870-w.val*g) < 2*need g d.val := by
  decide +kernel
theorem vanish (w d R B : Nat) (size : w ≤ 29)
    (pos : 0 < d) (hi : d < w) (b : B ≤ 870)
    (cost : need (58-w) d ≤ R) (h : R ≤ B)
    (cap : 2*R ≤ (58-w+2)*(B-w*(58-w))) : False := by
  have x := grid ⟨w,by omega⟩ ⟨d,by omega⟩ pos hi
  dsimp only at x
  have a := Nat.mul_le_mul_left (58-w+2)
    (show B-w*(58-w) ≤ 870-w*(58-w) by omega)
  omega
def EitherCase (B : Nat) : Prop :=
  (∃ k q d K : Nat, 0 < k ∧ k ≤ 28 ∧ d ≤ q ∧ 2*q ≤ K ∧
    (0 < d → 2*q+26 ≤ K) ∧ 1740+K+(30-q)*(k-d) ≤ 2*B+2*k) ∨
  (∃ w j R : Nat, w ≤ 29 ∧ 0 < j ∧ j < w ∧ need (58-w) j ≤ R ∧
    R ≤ B ∧ 2*R ≤ (58-w+2)*(B-w*(58-w)))
theorem oddFloor (B : Nat) (p : 0 < B) (e : B%2=0)
    (split : 0 < B → B ≤ 870 → EitherCase B) : 872 ≤ B := by
  by_cases h : B ≤ 870
  · rcases split p h with ⟨k,q,d,K,i,j,l,m,o,z⟩|⟨w,j,R,a,b,c,t,u,v⟩
    · obtain ⟨r,s⟩ := minimumCost B k K q d j m l z
      have a := s (by omega)
      omega
    · exact (vanish w j R B a b c h t u v).elim
  · omega
theorem rate (B P m : Nat) (b : 872 ≤ B) (c : B ≤ 30*P+m) :
    872 ≤ 30*P+m ∧ (m ≤ 1 → 30 ≤ P) := by omega
#print axioms minimumCost
#print axioms grid
#print axioms vanish
#print axioms oddFloor
#print axioms rate
end S720
