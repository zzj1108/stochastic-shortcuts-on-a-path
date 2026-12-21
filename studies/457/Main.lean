import Std
namespace Study457

theorem row : ∀ m k : Fin 6, ∀ e : Fin 2, let x:=m.val; let y:=k.val; let z:=e.val
    x+y≤5 → (z=1 → y=1) → (4*y+z)*x≤3*x*(x-1)+y*(y-1)+4*y+z := by decide
theorem partition (a b c d h s : Nat) (q : a+2*b+3*c+4*d=h)
    (i : 1≤a → 1≤s) (p : 360+20*(2*b+6*c+12*d)≥120*h+30*s) (l : h≤5) :
    h≤4 := by
  by_cases z : d=0
  · subst d
    omega
  · have t : d=1 := by omega
    subst d
    omega

-- audit
#print axioms row
#print axioms partition
end Study457
