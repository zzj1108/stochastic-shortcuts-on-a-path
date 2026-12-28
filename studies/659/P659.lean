import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S659
theorem capA (u h : Nat) (a : u ≤ 756)
    (b : 70*34 ≤ h) (c : 6*h ≤ 70*69+12*u) : False := by omega
theorem capB (u : Nat) (a : u ≤ 306)
    (b : 11*34 ≤ u+55) : False := by omega
theorem capC (u : Nat) (a : u ≤ 247)
    (b : 162+3*31 ≤ u+3) : False := by omega
theorem low (n e : Nat) (a : 2*n ≤ e)
    (j : e ≤ 3*2) : n ≤ 3 := by omega
theorem four (p : Nat) (a : 11 ≤ p)
    (b : p ≤ 4+3*2) : False := by omega

def exceptions (w : Nat) := 3*(2+5*w+w*(w-1)/2)
def price (w : Nat) :=
  3*(648-(if w < 2 then 0 else 27)) +
  2*(162-exceptions w)+3*(29*w-w*(w-1)/2-7)

theorem certificate : ∀ i : Fin 5, 2250 < price i.val := by decide +kernel
theorem large (u : Nat) (h : u ≤ 247) (j : 162 + 5*29 ≤ u+10) : False := by omega
theorem final (p w : Nat) (a : w < 5)
    (b : price w ≤ 30*p) : 76 ≤ p := by
  have h := certificate ⟨w,a⟩
  change 2250 < price w at h
  omega
#print axioms capA
#print axioms capB
#print axioms capC
#print axioms low
#print axioms four
#print axioms certificate
#print axioms large
#print axioms final
end S659
