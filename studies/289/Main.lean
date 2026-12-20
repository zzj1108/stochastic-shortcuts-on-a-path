import Std
namespace Layers
theorem add {G : Type} [Add G] [Zero G] (f g h : G → G)
    (z : ∀ x : G, x+0=x ∧ 0+x=x)
    (f0 : f 0=0) (g0 : g 0=0)
    (eqn : ∀ x y, h (x+y)=f x+g y) (x y : G) : h (x+y)=h x+h y := by
  have a := eqn x 0
  have b := eqn 0 y
  rw [(z x).1,g0,(z (f x)).1] at a
  rw [(z y).2,f0,(z (g y)).2] at b
  rw [eqn,a,b]
theorem spread (s k : Nat) (h : s+k=50) (ax : s=8) : k=42 := by omega
theorem direction (n : Nat) (h : n≤8) (m : (8-n)%7=0) : n=1 ∨ n=8 := by omega
theorem rows (x y : Nat) (h : x+y≤7) (p : 2≤x)
    (minima : x≤6 → 7*x≤7) : x=7 ∧ y=0 := by omega
theorem threshold (P r : Nat) (cnt : P=57+57-8+r) (high : 113≤P) :
    7≤r := by omega
#print axioms add
#print axioms spread
#print axioms direction
#print axioms rows
#print axioms threshold
end Layers
