import Std
namespace Study347
theorem spanSix (w a b c d e : Nat) (h : w+a+b+c+d+e = 12)
    (ha : w+a ≤ 2) (hb : w+b ≤ 2) (hc : w+c ≤ 2)
    (hd : w+d ≤ 2) (he : w+e ≤ 2) : False := by omega

theorem evenZero (z w t : Nat) (len : z+w=16) (even : w=2*t)
    (small : z ≤ 7) : z ≤ 6 := by omega

theorem forcedRank (r : Nat) (lo : 6 ≤ r) (up : 2*r ≤ 16) (six : r ≠ 6) :
    r=7 ∨ r=8 := by omega

def f (z : Int) : Int := z*(z-2)*(z-4)*(z-6)*(z-8)*(z-10)
def falling (z : Int) : Int :=
    -945*z + 945*z*(z-1) - 420*z*(z-1)*(z-2)
    + 105*z*(z-1)*(z-2)*(z-3)
    - 15*z*(z-1)*(z-2)*(z-3)*(z-4)
    + z*(z-1)*(z-2)*(z-3)*(z-4)*(z-5)

theorem expansion : ∀ z : Fin 17, f z.val = falling z.val := by decide
theorem values : (∀ k : Fin 6, f (2*(k.val:Int)) = 0) ∧
    f 12 = 46080 ∧ f 14 = 322560 ∧ f 16 = 1290240 := by decide

def moments (m a b c d : Int) : Int :=
    -945*1024*m*16 + 1890*256*m*120
    -2520*64*m*(560+3*a)
    +2520*16*m*(1820+3*(13*a+b))
    -1800*4*m*(4368+3*(78*a+12*b+c))
    +720*m*(8008+3*(286*a+66*b+11*c+d))

theorem rankSeven (a b c d x : Int) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : moments 4 a b c d = 46080*3*x + 1290240) :
    10*a+2*b+c+d = 168+16*x ∧ 168 ≤ 286*a+66*b+11*c+d := by
  unfold moments at h
  omega

theorem rankEight (b d : Int) (hb : 0 ≤ b) (hu : 4*b ≤ 16)
    (h : moments 16 0 b 0 d = 46080*3*b + 1290240) :
    d = 56+2*b ∧ 66*b+d=56+68*b ∧ 56 ≤ 66*b+d ∧ 66*b+d ≤ 328 := by
  unfold moments at h
  omega
#print axioms spanSix
#print axioms evenZero
#print axioms forcedRank
#print axioms expansion
#print axioms values
#print axioms rankSeven
#print axioms rankEight
end Study347
