import Std
namespace Study362

inductive Totals : Nat → Nat → Nat → Nat → Prop where
| nil : Totals 0 0 0 0
| add {r m q t k a b : Nat} (prev : Totals r m q t)
   (support : 2≤k) (edge : 19*a≤b) (weight : 27*k+1≤b)
   (tight : b=27*k+1 → k%27=2) :
   Totals (r+1) (m+k) (q+a) (t+b)

theorem sumBounds {r m q t : Nat} (h : Totals r m q t) :
    2*r ≤ m ∧ 19*q ≤ t ∧ 27*m+r ≤ t ∧
    (t=27*m+r → m%27=(2*r)%27) := by
  induction h with
  | nil => decide
  | @add r m q t k a b _ s d w f ih =>
    obtain ⟨u,v,z,l⟩ := ih
    refine ⟨by omega,by omega,by omega,?_⟩
    intro e
    have j := f (by omega)
    have g := l (by omega)
    omega

theorem projectRank (r m w s d D : Nat) (direct : 2*r≤D)
    (loss : D+2*w≤d+2*(m+r)) (positive : 2≤d) (iso : d≤2*s) :
    1≤s ∧ w≤m+s ∧ (s=1 → d=2) := by omega

theorem twoWords (w s a b c : Nat) (a0 : 58≤a) (b0 : 58≤b) (c0 : 58≤c)
    (count : a+b+c+2*s≤2*w+4) : 85+s≤w := by omega

theorem smallCase {r m q t : Nat} (h : Totals r m q t)
    (w s d : Nat) (n : 4≤r) (nonzero : 1≤s) (size : w≤m+s)
    (rank : s=1 → d=2) (distance : 58≤w)
    (double : 2≤s → 85+s≤w) (low : t≤2299) :
    s=1 ∧ d=2 ∧ 57≤m ∧ m≤84 ∧ w≤85 ∧ q≤121 ∧ 1543≤t := by
  obtain ⟨_,e,k,p⟩ := sumBounds h
  have u : m≤84 := by
    by_cases b : m≤84
    · exact b
    · have y := p (by omega)
      rw [show m=85 by omega, show r=4 by omega] at y
      contradiction
  have l : s=1 := by
    by_cases f : 2≤s
    · have := double f
      omega
    · omega
  have := rank l
  omega

theorem liftParity (edge i j : Bool) :
    (edge ^^ i ^^ j) = (edge ^^ j ^^ i) := by
  cases edge <;> cases i <;> cases j <;> decide

-- audit
#print axioms sumBounds
#print axioms projectRank
#print axioms twoWords
#print axioms smallCase
#print axioms liftParity
end Study362
