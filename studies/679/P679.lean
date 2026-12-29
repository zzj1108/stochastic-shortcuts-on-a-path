import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S679
def closed (a b c d e f g h i : Bool) : Bool :=
  (!true || !a || i) &&
  (!true || !b || h) &&
  (!true || !c || g) &&
  (!true || !d || i) &&
  (!true || !e || h) &&
  (!true || !f || g) &&
  (!a || !b || f) &&
  (!a || !c || e) &&
  (!a || !d || i) &&
  (!a || !g || f) &&
  (!a || !h || e) &&
  (!b || !c || d) &&
  (!b || !e || h) &&
  (!b || !g || f) &&
  (!b || !i || d) &&
  (!c || !f || g) &&
  (!c || !h || e) &&
  (!c || !i || d) &&
  (!d || !e || c) &&
  (!d || !f || b) &&
  (!d || !g || c) &&
  (!d || !h || b) &&
  (!e || !f || a) &&
  (!e || !g || c) &&
  (!e || !i || a) &&
  (!f || !h || b) &&
  (!f || !i || a) &&
  (!g || !h || true) &&
  (!g || !i || true) &&
  (!h || !i || true)
theorem remote : ∀ a b c d e f g h i : Bool,
    closed a b c d e f g h i = true →
    (a && b && c && d && e && f && g && h && i) = true ∨
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat ≤ 2 := by decide +kernel
theorem load (t c r : Nat) (active : 0 < r) (mass : r ≤ 3*t+c)
    (overlap : 0 < t → c=0 → 6 ≤ 2*(t-1)) : 4 ≤ t+4*c := by
  by_cases h : c=0
  · have e := overlap (by omega) h
    omega
  · omega
theorem boundary (t c r : Nat) (active : 22 ≤ r) (mass : r ≤ 3*t+c) :
    8 ≤ t+4*c := by omega
theorem growth (s t : Nat) (h : s ≤ t) (l : t ≤ 1625) :
    s*(3250-s) ≤ t*(3250-t) := by
  have e := Nat.mul_le_mul_left (t-s) (show s+t ≤ 3250 by omega)
  have w := Nat.mul_le_mul_right s h
  have z := Nat.mul_le_mul_right t h
  have p := Nat.mul_le_mul_right 3250 h
  simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
  rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
  omega
theorem obstruction (t : Nat) (cap : t ≤ 904)
    (mix : 100*(36*3250-57*t)^2 ≤ 64*(3250-100)*(t*(3250-t))) :
    False := by
  have u := growth t 904 cap (by decide)
  have p : 36*3250-57*904 ≤ 36*3250-57*t := by omega
  have q := Nat.mul_le_mul p p
  simp only [Nat.pow_two] at mix
  omega

theorem conclusion (s j p d rem rank : Nat)
    (wt : 4*(s+j) ≤ 10*p+8*d)
    (peel : s ≤ 804 → rem ≤ 99)
    (upper : s ≤ 804 → rank ≤ s+rem+j)
    (low : s ≤ 804 → 904 ≤ rank) :
    3220 ≤ 10*p+8*d := by
  by_cases h : s ≤ 804
  · have a := peel h
    have b := upper h
    have c := low h
    omega
  · omega
#print axioms remote
#print axioms load
#print axioms boundary
#print axioms growth
#print axioms obstruction
#print axioms conclusion
end S679
