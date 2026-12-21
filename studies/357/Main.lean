import Std
namespace Study357

theorem balanced (x y z t b : Nat)
    (two : x + b + y = t + b + z) : x+y = t+z := by omega

theorem equalInside (d x y r : Nat) (large : 2 ≤ r)
    (e : d+(r-1)*x=d+(r-1)*y) : x=y := by
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<r-1) (Nat.add_left_cancel e)

theorem follow (b c a f m : Nat) (many : m>0)
    (h : b*c=m) (z : (1+a+f)*c=m) : b=1+a+f := by
  have hc : c>0 := by
    by_cases e : c=0
    · rw [e, Nat.mul_zero] at h; omega
    · omega
  exact Nat.eq_of_mul_eq_mul_right hc (h.trans z.symm)

theorem options (r a : Nat) (hr : 3≤r)
    (eq : a+r*(1+2*a)=57) : r=11 ∨ r=57 := by
  have h := Nat.mul_le_mul_left r (by omega : 1≤1+2*a)
  have h' := Nat.mul_le_mul_right (1+2*a) hr
  have x : a<9 := by omega
  have e : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at eq <;> omega

theorem noEleven (p q : Nat) (tr : p+q=121) (same : p=q) : False := by omega

theorem cycle (a b c d e : Nat) (deg : a+(1+b+c)+(1+e+d)=57) :
    a+b+c+d+e=55 := by omega
theorem oddCross (b c d e f : Nat)
    (y : b+2*d=57) (z : c+2*e=57) (h : 2*f=1+b+c) :
    False := by omega

-- audit
#print axioms balanced
#print axioms equalInside
#print axioms follow
#print axioms options
#print axioms noEleven
#print axioms cycle
#print axioms oddCross
end Study357
