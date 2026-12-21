import Std
namespace Study345
def allowed (n : Nat) : Prop := 16 ≤ n ∧ n ≤ 40 ∧ n%3 = 1

theorem smaller (a b : Nat) (h : a+b=13) :
    min a b ≤ 6 ∧ 7 ≤ max a b := by omega

theorem casesThirteen (a b : Nat) (h : a+b=13)
    (prior : min a b ≥ 5) :
    (min a b = 5 ∧ max a b = 8) ∨ (min a b = 6 ∧ max a b = 7) :=
  by omega

theorem noThirteen (a b : Nat) (h : a+b=13)
    (prior : min a b ≥ 5)
    (f : min a b = 5 → max a b ≠ 8)
    (s : min a b = 6 → max a b ≠ 7) : False := by
  rcases casesThirteen a b h prior with hf | hs
  · exact f hf.1 hf.2
  · exact s hs.1 hs.2

theorem bounds (a b : Nat) (tot : a+b=56)
    (ma : a%3=1) (mb : b%3=1)
    (la : 13 ≤ a) (lb : 13 ≤ b)
    (na : a ≠ 13) (nb : b ≠ 13) : allowed a ∧ allowed b := by
  unfold allowed
  omega

theorem values (a : Nat) (h : allowed a) :
    a=16 ∨ a=19 ∨ a=22 ∨ a=25 ∨ a=28 ∨ a=31 ∨ a=34 ∨ a=37 ∨ a=40 := by
  unfold allowed at h
  omega

theorem smallerExtension {α : Type} (key : α → Nat) (x y : α)
    (p q : Nat) (less : key x < key y) :
    min (key x) p < key y ∧ min (key x) q < key y := by omega

theorem firstRank (r d n : Nat) (range : r ≤ d) (length : d ≤ n)
    (high : n < r) : False := by omega

theorem coverage :
    4118065+75958 = 4194023 ∧ 4194023-3406013=788010 ∧
    772889+14998+111+12=788010 ∧
    431236+973=432209 ∧ 427962+4208+21+18=432209 ∧
    290118848+565936=290684784 ∧ 835997+1896=837893 := by decide

theorem triangleEnvelope (negative positive : Nat) (h : negative + positive = 55)
    (b : allowed negative) : 15 ≤ positive ∧ positive ≤ 39 ∧ positive%3=0 := by
  unfold allowed at b
  omega
#print axioms smaller
#print axioms casesThirteen
#print axioms noThirteen
#print axioms bounds
#print axioms values
#print axioms smallerExtension
#print axioms firstRank
#print axioms coverage
#print axioms triangleEnvelope
end Study345
