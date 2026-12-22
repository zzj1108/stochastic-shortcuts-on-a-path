import Std
namespace Rectangle
theorem split (a b n : Nat) (eq : a+b=7) (p : 1≤a ∧ a≤b)
    (e : 2*a*b+n=31) : n=19 ∨ n=11 ∨ n=7 := by
  have t : (a=1 ∧ b=6) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=4) := by omega
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
theorem filler (a b k : Nat) (l : a≤k) (r : b+k≤7) :
    (k-a)+(7-k-b)=7-a-b := by omega
theorem counts : 831321035+34597290+1922800=867841125 ∧
    792+120=912 ∧ 8+29+3+49+3+43+3=138 := by decide
theorem transfer (p e : Nat) (h : 93≤p) (old : 33≤e)
    (reconstruction : e=33 → p+e≤57+49) : 34≤e := by omega
theorem gap (p L m d : Nat) (prior : p≤150) (loss : p+L=400)
    (low : 34≤m) (lines : 8*m≤L+7*d)
    (projection : p=150 → 4≤d → 35≤m)
    (plane : 57*8*d≤8*L) : p≤149 := by
  by_cases eq : p=150
  · have := projection eq (by omega)
    omega
  · omega
theorem endpoint (d e rest : Nat) (pos : 34≤e) (others : 7*34≤rest)
   (sum : e+rest=251+7*d) : 3≤d ∧ (d=3 → e=34) := by omega
theorem internal (e d1 d2 d3 d4 d5 d6 d7 d8 : Nat)
 (s : e=d1+d2+d3+d4+d5+d6+d7+d8)
 (a : 5≤d1) (b : 5≤d2) (c : 5≤d3) (d : 5≤d4)
 (f : 5≤d5) (g : 5≤d6) (h : 5≤d7) (i : 5≤d8) : 40≤e := by omega
#print axioms split
#print axioms filler
#print axioms counts
#print axioms transfer
#print axioms gap
#print axioms endpoint
#print axioms internal
end Rectangle
