import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S644
theorem commonOutgoing {V : Type} (W : V → Prop)
    (e : Int) (r : V → Int)
    (rule : ∀ x y, W x → W y → x ≠ y → e * r x = r y)
    (third : ∀ x y, W x → W y → x ≠ y →
       ∃ z, W z ∧ z ≠ x ∧ z ≠ y) :
    ∀ x y, W x → W y → r x = r y := by
  intro x y a b
  by_cases h : x = y
  · rw [h]
  obtain ⟨z,c,d,f⟩ := third x y a b h
  exact (rule z x c a d).symm.trans (rule z y c b f)

theorem oneError (a b c g err : Int) (unit : g = 1 ∨ g = -1)
    (clean : a = b) (equal : b = c) (test : g*(a-c) = err)
    (nz : err ≠ 0) : False := by
  rcases unit with h|h <;> rw [h] at test <;> omega

theorem cleanSlot (d q r hit : Nat) (small : q + r < d)
    (bound : hit ≤ r) : hit < d-q := by omega

theorem blocked (d qv qu r badZ badW dup : Nat)
    (exhaust : d-1 ≤ badZ + badW + dup)
    (u : badZ + 1 ≤ qu) (v : badW + 1 ≤ qv)
    (p : dup + 1 ≤ r) : d + 2 ≤ qu + qv + r := by omega

theorem generalBound (d qv qu r a b c : Nat)
    (h : d-1 ≤ a+b+c)
    (i : a ≤ qu) (j : b ≤ qv) (k : c+1 ≤ r) :
    d ≤ qu+qv+r := by omega

theorem degree57 (s r qv qu : Nat) (exterior : 5 * (57-r) ≤ s ∨
    59 ≤ qv + qu + r) (small : s ≤ 160) (low : r ≤ 24) :
    35 ≤ qv+qu := by omega
#print axioms commonOutgoing
#print axioms oneError
#print axioms cleanSlot
#print axioms blocked
#print axioms generalBound
#print axioms degree57
end S644
