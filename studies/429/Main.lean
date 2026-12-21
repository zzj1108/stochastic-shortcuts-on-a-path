import Std
namespace Study429

theorem closure (d : Nat) (h : d < 7) (c : (5*d)%7=0) : d=0 := by omega
theorem recovery (a b n : Nat) (h : a+n=20) (k : b+n=20)
    (w : a+b+n≤30) : 10≤n := by omega
theorem noReverse (a b n : Nat) (h : a+n=30) (k : b+n=30)
    (e : n=20) (cap : a+b+n≤38) : False := by omega
theorem bigger (m : Nat) (lo : 6≤m) (e : m%2=0) (ne : m≠6) : 8≤m := by omega

-- audit
#print axioms closure
#print axioms recovery
#print axioms noReverse
#print axioms bigger
end Study429
