import Std
namespace Study338
theorem signs (c : Nat) (h : c≤2) (e : (2*c)%3=0) : c=0 := by omega
theorem prime (p : Nat) (h : 12*2≤p+1) (l : 2*p≤57)
 (a : p%2≠0) (b : p%3≠0) (c : p%5≠0) : p=23 := by
 have e : p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 := by omega
 rcases e with e|e|e|e|e|e <;> subst p <;> simp_all
theorem fixed (r n : Nat) (a : r≤9) (b : 13≤23*n+r) (c : 23*n+r≤43) : n=1 := by omega
theorem labels (x y z : Bool) (a : x≠y) (b : y≠z) (c : x≠z) : False := by
 cases x <;> cases y <;> cases z <;> simp_all
#print axioms signs
#print axioms prime
#print axioms fixed
#print axioms labels
end Study338
