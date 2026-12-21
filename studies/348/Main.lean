import Std
namespace Study348
def f (z : Int) : Int := z*(z-2)*(z-4)*(z-6)*(z-8)
def expand (z : Int) : Int :=
    105*z - 105*z*(z-1) + 45*z*(z-1)*(z-2)
    -10*z*(z-1)*(z-2)*(z-3) + z*(z-1)*(z-2)*(z-3)*(z-4)

theorem polynomial : ∀ z : Fin 17, f z.val = expand z.val := by decide
theorem values : (∀ i : Fin 5, f (2*(i.val:Int)) = 0) ∧
    f 10 = 3840 ∧ f 12 = 23040 ∧ f 14 = 80640 ∧ f 16 = 215040 := by decide

def moment (a b c : Int) : Int :=
    105*4096*16 -210*1024*120
    +270*256*(560+3*a)
    -240*64*(1820+3*(13*a+b))
    +120*16*(4368+3*(78*a+12*b+c))

theorem sixLines (a b c d x y : Int)
    (five : moment a b c = 3840*3*y+23040*3*x+215040)
    (six : 10*a+2*b+c+d=168+16*x)
    (sub : y ≤ d) (w : 0 ≤ x) (v : 0 ≤ b) :
    2*y+d=168+4*x+2*b ∧ 56 ≤ d := by
  unfold moment at five
  omega

theorem otherRank (b d : Int) (h : d = 56+2*b) (hb : 0 ≤ b) :
    56 ≤ d := by omega

theorem remaining (h k : Nat) (t : h+k=16) (l : h=6) : k=10 := by omega

theorem newBoundary (a b : Nat) (n : a+b=56)
    (h : 16 ≤ a ∧ a%3=1) (k : 16 ≤ b ∧ b%3=1)
    (u : a ≠ 16) (v : b ≠ 16) :
    19 ≤ a ∧ a ≤ 37 ∧ 19 ≤ b ∧ b ≤ 37 := by omega

theorem projectedCounts : (4^4-1)/3=85 ∧ (4^3-1)/3=21 ∧ 3^4=81 := by decide
theorem listValues (n : Nat) (h : 19 ≤ n ∧ n ≤ 37 ∧ n%3=1) :
    n=19 ∨ n=22 ∨ n=25 ∨ n=28 ∨ n=31 ∨ n=34 ∨ n=37 := by omega
theorem positiveTriangles (a p : Nat) (h : 19 ≤ a ∧ a ≤ 37 ∧ a%3=1)
    (t : a+p=55) : 18 ≤ p ∧ p ≤ 36 ∧ p%3=0 := by omega
#print axioms polynomial
#print axioms values
#print axioms sixLines
#print axioms otherRank
#print axioms remaining
#print axioms newBoundary
#print axioms projectedCounts
#print axioms listValues
#print axioms positiveTriangles
end Study348
