import Std
namespace Reconstruction
theorem twoLines {L P : Type} (onL : L → P → Prop)
    (ax : ∀ a b x y, onL a x → onL a y → onL b x → onL b y → x=y ∨ a=b)
    {a b : L} {x y : P} (ne : a≠b) (u : onL a x) (v : onL a y)
    (s : onL b x) (t : onL b y) : x=y := (ax a b x y u v s t).resolve_right ne
theorem invert (q n f : Nat) (eqn : q*q+q+q*n=q*q+f) :
    f=q*(1+n) := by rw [Nat.mul_add,Nat.mul_one]; omega
theorem noRoom (q t rest extra : Nat) 
    (budget : rest+extra=q*t) (occupied : rest≥q*t) : extra=0 := by omega
theorem gap (P e N : Nat) (low : 93≤P) (defect : e≤57)
    (count : N+57=P+e) (small : e=0 ∨ 14≤e)
    (classification : 14≤e → e≤29 → N≤7*7) :
    e=0 ∨ 30≤e := by
  by_cases h : 14≤e
  · by_cases k : e≤29
    · have := classification h k; omega
    · omega
  · omega
#print axioms twoLines
#print axioms invert
#print axioms noRoom
#print axioms gap
end Reconstruction
