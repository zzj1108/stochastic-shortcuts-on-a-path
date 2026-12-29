import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S693
def fee (g u : Nat) :=
  if 4*u < g*g then (g*(g-1)+(g-3)-2*u)/(g-2) else 0
def cap (m : Nat) : Nat → Nat
 | 0 => 820
 | i+1 => let u := cap m i
          u - max m (fee (58-i) u)
theorem cost (g t u L : Nat) (p : 3 ≤ g) (h : t ≤ u)
    (e : 4*t < g*g → g*(g-1) ≤ 2*t+(g-2)*L) :
    fee g u ≤ L := by
  unfold fee
  split
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < g-2)).mpr
    rw [Nat.succ_mul L,Nat.mul_comm L]
    have k := e (by omega)
    omega
  · omega
def Run (t L : Nat → Nat) : Prop :=
  t 0 ≤ 820 ∧ 0 < L 28 ∧ L 28 ≤ t 28 ∧
  (∀ i, i < 28 → t (i+1)+L i = t i ∧ L 28 ≤ L i) ∧
  (∀ i, i ≤ 28 → let g := 58-i
                 4*t i < g*g → g*(g-1) ≤ 2*t i+(g-2)*L i)
theorem track (t L : Nat → Nat) (r : Run t L) (m : Nat) (b : m ≤ L 28)
    (i : Nat) (h : i ≤ 28) : t i ≤ cap m i := by
  induction i with
  | zero => exact r.1
  | succ i ih =>
    have u := ih (by omega)
    obtain ⟨a,c⟩ := r.2.2.2.1 i (by omega)
    have q := cost (58-i) _ _ _ (by omega) u (r.2.2.2.2 i (by omega))
    rw [cap]
    omega
theorem cert : ∀ m : Fin 29, cap m.val 28 < m.val ∨
    m.val < fee 30 (cap m.val 28) := by decide +kernel
theorem stop (t L : Nat → Nat) (r : Run t L) : False := by
  have v := r.2.2.1
  have z : L 28 < 29 := by
    apply Nat.lt_of_not_ge
    intro h
    have y := track t L r 29 (by omega) 28 (by omega)
    have e : cap 29 28 < 29 := by decide +kernel
    omega
  have a := track t L r (L 28) (by omega) 28 (by omega)
  have d := cost 30 _ _ _ (by omega) a (r.2.2.2.2 28 (by omega))
  have w : cap (L 28) 28 < L 28 ∨ L 28 < fee 30 (cap (L 28) 28) :=
    cert ⟨_,z⟩
  omega
#print axioms cost
#print axioms track
#print axioms cert
#print axioms stop
end S693
