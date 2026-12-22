import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Stationary
-- a + b*sqrt(2). This file checks the exact finite coefficient identities.
structure Q2 where
  a : Int
  b : Int
  deriving DecidableEq
instance : Add Q2 := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub Q2 := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul Q2 := ⟨fun x y => ⟨x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩
def zero : Q2 := ⟨0,0⟩
-- Coefficients in degrees 0,1,2, truncated modulo p^3.
structure Jet where
  b : Q2
  l : Q2
  s : Q2
  deriving DecidableEq
instance : Add Jet := ⟨fun x y => ⟨x.b+y.b,x.l+y.l,x.s+y.s⟩⟩
instance : Sub Jet := ⟨fun x y => ⟨x.b-y.b,x.l-y.l,x.s-y.s⟩⟩
instance : Mul Jet := ⟨fun x y => ⟨x.b*y.b,x.l*y.b+x.b*y.l,x.b*y.s+x.l*y.l+x.s*y.b⟩⟩
def K (n : Int) : Jet := ⟨⟨n,0⟩,zero,zero⟩
def p : Jet := ⟨zero,⟨1,0⟩,zero⟩
def q := K 1 - p
def D := K 2058
def A : Q2 := ⟨-1029,1029⟩
def B : Q2 := ⟨3087,-1029⟩
def V : Q2 := ⟨-3528,3234⟩
def a : Jet := ⟨A,zero,⟨12124,-8827⟩⟩
def x : Jet := ⟨B,zero-V,⟨-11920,8787⟩⟩
def y : Jet := ⟨B,zero,⟨-18748,13233⟩⟩
def z : Jet := ⟨B,V,⟨-8896,3957⟩⟩
-- Left and right derivatives multiplied by 4*2058^2. Coordinates scaled by 2058.
def left (u v : Jet) := K 8*u*(D-u) - K 4*D*(v-u) + K 3*(v-u)*(v-u)
def right (u v : Jet) := K 4*D*(v-u) - K 3*(v-u)*(v-u) - K 8*v*(D-v)
theorem residuals :
    left a x + q*left a y + q*q*left a z = K 0 ∧
    right a x + p*left x y + p*q*left x z = K 0 ∧
    q*right a y + p*right x y + p*left y z = K 0 ∧
    q*q*right a z + p*q*right x z + p*right y z = K 0 := by
  decide +kernel
theorem imbalance : x.s + z.s - (y.s + y.s) = (⟨16680,-13722⟩ : Q2) := by
  decide +kernel
-- If r/s is greater than 7/5, the imbalance numerator 16680*s - 13722*r is negative.
theorem negative (r s : Int) (hs : 0<s) (h : 7*s < 5*r) :
    16680*s - 13722*r < 0 := by omega
#print axioms residuals
#print axioms imbalance
#print axioms negative
end Stationary
