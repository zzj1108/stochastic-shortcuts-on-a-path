import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S645
theorem reference {α : Type} (h : α → Int)
    (W : α → Prop) (i : Int) (y : α)
    (hy : W y) (ref : i = h y)
    (common : ∀ a b, W a → W b → h a = h b) :
    ∀ z, W z → i = h z :=
  fun z hz => ref.trans (common y z hy hz)

theorem exteriorSum {α : Type} (f : α → Int) (z : α)
    (lhs : Int) (cancel : lhs = 0) (expansion : lhs = 0 - f z) :
    f z = 0 := by omega

theorem maximumLoss (q r e others bad jumps : Nat)
    (budget : 56 ≤ bad + jumps + others)
    (a : bad + 1 ≤ q) (b : jumps ≤ e)
    (c : others + 5 ≤ r) : 62 ≤ q + r + e := by omega

theorem centerTest (r inside q : Nat) (lim : 2 ≤ r ∧ r ≤ 54)
    (h : q ≤ 57) (a : q < 57-r)
    (b : inside ≤ r) :
    3 ≤ 57-q ∧ inside < 57-q := by omega

theorem branches (s q e t r : Nat)
    (h : q + t + 1 = s) (j : e * (56-r) ≤ t) :
    e * (56-r) + q + 1 ≤ s := by omega

theorem lowRow (s q e r : Nat) (small : s ≤ 160)
    (h : e * (56-r) + 5 ≤ s) (l : r ≤ 24)
    (j : 62 ≤ q + r + e) : 34 ≤ q := by
  have p : 32 ≤ 56-r := by omega
  have z := Nat.mul_le_mul_left e p
  omega

theorem support (s : Nat) (q : Nat) (h : q ≥ 34)
    (g : 4*q+1 ≤ s) : s ≥ 137 := by omega
#print axioms reference
#print axioms exteriorSum
#print axioms maximumLoss
#print axioms centerTest
#print axioms branches
#print axioms lowRow
#print axioms support
end S645
