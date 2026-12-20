import Std
set_option autoImplicit false
namespace Extra

theorem choose (L sum : Nat) (l : L≤237) (ray : sum=L+35)
    (allLarge : 7*39≤sum) : False := by omega
theorem one (b r : Nat) (pos : 1≤r) (m : 7*r≤b) (h : 64*b≤38*(7+b)) :
    r=1 := by omega
theorem ordinary (m n : Nat) (sum : m+n=7) (few : n≤2) : 5≤m := by omega

theorem peel (q known f : Nat) (inv : 49+7*q=7*known+f) : f%7=0 := by omega

theorem pair (i j : Nat) (inv : 49=42+i+j) (positive : 0<i)
    (multiple : i%7=0) : j=0 := by omega

theorem incompatible (i j : Nat) (inv : 49=42+i+j) (positive : 0<i)
    (multiple : i%7=0) (extra : 0<j) : False := by
  have := pair i j inv positive multiple
  omega

theorem global14 (P L : Nat) (eq : P+L=400) (bound : 238≤L) : P≤162 := by omega
#print axioms choose
#print axioms one
#print axioms ordinary
#print axioms peel
#print axioms pair
#print axioms incompatible
#print axioms global14
end Extra
