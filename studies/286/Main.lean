import Std
namespace Residual
theorem spectrum (p n : Int) (dim : 1+342+112+p+n=2793)
    (trace : 48-342-112+7*p-8*n=0) : p=1274 ∧ n=1064 := by omega
theorem noClique (n : Nat) (a : 57≤n) (b : n≤1+7*(7-1)) : False := by omega
theorem connected (u c : Nat) (a : u+c=49+49) (b : u≤57) : 41≤c := by omega
theorem extend {X Y Z : Type} (f g : X → Y) (neigh : Y → Z)
    (unique : ∀ a b, neigh a = neigh b → a=b)
    (outside : ∀ x, neigh (f x) = neigh (g x)) : f=g := by
  funext x
  exact unique _ _ (outside x)
theorem scaling : 399*7=2793 ∧ 343*57=2793*7 ∧ 57*49=2793 := by decide
#print axioms spectrum
#print axioms noClique
#print axioms connected
#print axioms extend
#print axioms scaling
end Residual
