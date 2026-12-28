import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S660
theorem cut (a b c : Nat) (x : 58 ≤ a) (y : a ≤ 1625)
    (e : 50*a*(3250-a) ≤ 3250*b) (cost : b ≤ 2*c) :
    1425 ≤ c := by
  have l := Nat.mul_le_mul_left (50*a) (show 1625 ≤ 3250-a by omega)
  by_cases t : 114 ≤ a
  · omega
  have v := Nat.mul_le_mul_left (50*a) (show 3137 ≤ 3250-a by omega)
  by_cases z : 60 ≤ a
  · omega
  have r := Nat.mul_le_mul_left (50*a) (show 3191 ≤ 3250-a by omega)
  by_cases w : 59 ≤ a
  · omega
  have f : a = 58 := by omega
  rw [f] at e
  omega

theorem outside (h m n z : Nat)
    (inc : 2*h+2*z ≤ 2*m) (deg : n ≤ h) :
    n+z ≤ m := by omega

theorem cover (n r : Nat) (a : n-r ≤ r*(r-1)/2) :
    2*n ≤ 2*r+r*(r-1) := by omega

theorem copies (n q t x : Nat) (a : t+2*x ≤ q)
    (b : q ≤ n+2*x) : t ≤ n := by omega

def lowerCover (n : Nat) :=
  if n ≤ 6 then 3 else if n ≤ 10 then 4 else if n ≤ 15 then 5
  else if n ≤ 21 then 6 else if n ≤ 28 then 7 else if n ≤ 36 then 8
  else if n ≤ 45 then 9 else 10
def price (n m : Nat) := lowerCover n * (58-n)+n-m

theorem certified28 : ∀ i : Fin 24,
    17 * min 10 (i.val+5) < price (i.val+5) 28 := by decide +kernel
theorem certified36 : ∀ i : Fin 32,
    16 * min 10 (i.val+5) < price (i.val+5) 36 := by decide +kernel
theorem certified8 : ∀ i : Fin 4,
    24 * min 10 (i.val+5) < price (i.val+5) 8 := by decide +kernel

def envelope (p d : Nat) :=
  (d ≤ 3 → 98 ≤ p) ∧ (d ≤ 4 → 90 ≤ p) ∧
  (d ≤ 5 → 88 ≤ p) ∧ (d ≤ 7 → 76 ≤ p) ∧
  (d ≤ 9 → 25 ≤ p) ∧ (d ≤ 29 → 18 ≤ p) ∧
  (d ≤ 36 → 17 ≤ p)

theorem combine (p d m : Nat) (a : m ≤ d) (b : m%2=0)
    (casesH : ( (d ≤ 3 → 98 ≤ p) ∧
      min (18*(57-(d+m/3))) (16*(61-(d+m/3))) ≤ 10*p )
      ∨ 102 ≤ p+m ∨ (6 ≤ m ∧ (m = 6 → 76 ≤ p) ∧
      (m ≤ 8 → 25 ≤ p) ∧ (m ≤ 28 → 18 ≤ p) ∧ (m ≤ 36 → 17 ≤ p))) :
    envelope p d := by unfold envelope; omega

theorem unconditional (p d a : Nat) (h : 128 ≤ a)
    (upper : a ≤ 30*p+d) : 128 ≤ 30*p+d := by omega
#print axioms cut
#print axioms outside
#print axioms cover
#print axioms copies
#print axioms certified28
#print axioms certified36
#print axioms certified8
#print axioms combine
#print axioms unconditional
end S660
