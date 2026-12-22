import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace HubSwitch
-- A coordinate u stands for u/B. A probability p stands for p/M.
def B : Int := 10^22
def M : Int := 10^30
def L : Int := 163550351076339787979308972493
def R : Int := L+1
-- 12 B^3 times the pair polynomial
def segment (x y : Int) :=
  let s := y-x
  (-6)*s*(B-s)*B-s^3+6*s*(x+y-B)^2
-- 12 M^2 B^3 times each of the reduced costs
def hub (p a b c d : Int) :=
  let q := M-p
  M^2*segment a b+M*q*segment a c+q^2*segment a d+
    p*(M*segment b c+q*segment b d+M*segment c d)
def wedge (p a b c d : Int) :=
  let q := M-p
  let r := b-a
  let toll := -12*a*c-12*a*d+24*a*B+3*c^2+6*c*d-3*c*r-12*c*B-9*d^2+3*d*r+12*d*B+9*r^2-6*r*B
  let s := segment a c + segment a d + segment b d
  let t := 2*segment a c + 2*segment c d + r*toll + segment a b + segment b d
  let u := segment a b + segment b c + segment c d
  q^2*s + p*q*t + p^2*u
def H (p : Int) := hub p 2036126807386875799839 7129588505911095635644
  7899162127267117607122 8474906944345895501693
def W (p : Int) := wedge p 1863773190445809202694 2515138210764112251574
  7151915409023737403456 8229332800905477258742
def den := 12*M^2*B^3
theorem endpoint :
    0<L ∧ L<R ∧ R<M ∧ 10^38 * (W L - H L) > den ∧
    10^38 * (H R - W R) > den := by decide +kernel

-- Truth for the optimized costs if the indicated errors have been bounded.
theorem robust (hl wl hr wr : Int)
    (a : hl ≤ 10^38*H L) (b : 10^38*W L ≤ wl+den)
    (c : wr ≤ 10^38*W R) (d : 10^38*H R ≤ hr+den) : hl<wl ∧ wr<hr := by
  have e := endpoint.2.2.2.1
  have f := endpoint.2.2.2.2
  rw [Int.mul_sub] at e f
  omega
#print axioms endpoint
#print axioms robust
end HubSwitch
