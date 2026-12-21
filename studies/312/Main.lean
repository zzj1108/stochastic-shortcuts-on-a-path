import Std
namespace Study312
theorem lattice (p q d : Int) (c : 54*p+56*q=110*d) :
 p=d+28*(p+q-2*d) ∧ q=d-27*(p+q-2*d) := by omega
theorem classify (p q d k : Int) (h : d≤27) (l : 0≤p) (r : 0≤q)
 (e : p=d+28*k) (f : q=d-27*k) :
 (p=d ∧ q=d) ∨ (d=27 ∧ p=55 ∧ q=0) := by
 have a : k≥0 := by omega
 have b : k≤1 := by omega
 by_cases z : k=0
 · left; omega
 · right; omega
theorem regular (u v d : Int) (h : u+v+2*d=55*d) (j : 7*u=8*v+2*d) :
 5 ∣ d := by
 refine ⟨57*d-2*u, ?_⟩
 omega
theorem exceptional (u v : Int) (h : u+v+55=55*27) (j : 7*u=8*v+110) :
 u=770 ∧ v=660 := by omega
#print axioms lattice
#print axioms classify
#print axioms regular
#print axioms exceptional
end Study312
