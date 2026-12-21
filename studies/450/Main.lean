import Std
namespace Study450

def wt (m : Nat) := [0,0,2,9,36][m]?.getD 0
theorem share : ∀ m a : Fin 6, let x:=m.val; let y:=a.val
    x+y≤5 → y*wt x≤3*x*(x-1) ∧ (x=2 → y*wt x=3*x*(x-1) → y=3) := by decide
theorem lines : ∀ m : Fin 5, let x:=m.val
    2*x≤wt x+2 ∧ 7*x≤wt x+12 ∧ 27*x≤wt x+72 ∧
    (2*x=wt x+2 ↔ x=1 ∨ x=2) := by decide
theorem caps (d h W : Nat) (l : 2≤d) (r : d≤6) (s : W≤60*d*(d-1))
    (a : (40*d)*h≤W+60*h) (b : (140*d)*h≤W+360*h)
    (c : (540*d)*h≤W+2160*h) :
    h≤6 ∧ (4≤d → h≤3) ∧ (5≤d → h≤2) ∧ (d=6 → h≤1) ∧
    (h=6 → W=60*d*(d-1) ∧ 40*d*h=W+60*h) := by
  have q : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases q with e|e|e|e|e <;> subst d <;> simp_all <;> omega

-- audit
#print axioms share
#print axioms lines
#print axioms caps
end Study450
