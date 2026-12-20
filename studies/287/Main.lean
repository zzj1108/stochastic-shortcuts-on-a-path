import Std
namespace Rectangle
theorem split (a b n : Nat) (eq : a+b=7) (p : 1≤a ∧ a≤b)
    (e : 2*a*b+n=30) : n=18 ∨ n=10 ∨ n=6 := by
  have t : (a=1 ∧ b=6) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=4) := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
theorem filler (a b k : Nat) (l : a≤k) (r : b+k≤7) :
    (k-a)+(7-k-b)=7-a-b := by omega
theorem counts : 603+162+24=789 ∧ 86+38+10+6+2=142 := by decide
theorem classify (e P : Nat) (p : 93≤P) (d : 30≤e)
    (regular : e≤32 → P+e≤57+49) : 33≤e := by omega
theorem gap (m d : Nat) (low : 33≤m) (inc : 8*m≤242+7*d)
    (hlocal : 4≤d → 34≤m) (hglobal : 57*8*d≤8*242) : False := by
  have := hlocal (by omega)
  omega
#print axioms split
#print axioms filler
#print axioms counts
#print axioms classify
#print axioms gap
end Rectangle
