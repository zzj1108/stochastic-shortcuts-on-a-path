import Std
set_option autoImplicit false

namespace Pell

-- Numeral coefficients are expanded before sorting the quadratic monomials.
private theorem three (x : Int) : 3*x = x+x+x := by omega
private theorem four (x : Int) : 4*x = x+x+x+x := by omega
private theorem two (x : Int) : 2*x = x+x := by omega

def norm (z w : Int) := z*z-2*(w*w)
def step (s : Int × Int) : Int × Int := (3*s.1+4*s.2,2*s.1+3*s.2)

theorem step_norm (s : Int × Int) :
    norm (step s).1 (step s).2 = norm s.1 s.2 := by
  rcases s with ⟨z,w⟩
  simp only [norm,step,three,four,two,Int.add_mul,Int.mul_add]
  rw [Int.mul_comm w z]
  omega

def orbit (s : Int × Int) : Nat → Int × Int
  | 0 => s
  | k+1 => step (orbit s k)

theorem orbit_norm (s : Int × Int) (k : Nat) :
    norm (orbit s k).1 (orbit s k).2 = norm s.1 s.2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_norm _).trans ih

theorem slow_norm (k : Nat) : norm (orbit (7,5) k).1 (orbit (7,5) k).2 = -1 :=
  (orbit_norm _ _).trans (by decide)

theorem fast_norm (k : Nat) : norm (orbit (21,15) k).1 (orbit (21,15) k).2 = -9 :=
  (orbit_norm _ _).trans (by decide)

-- With z=2m-1, w=2l+1 the station count is z+w+2.
def size (s : Int × Int) := s.1+s.2+2

theorem positive_orbit (s : Int × Int) (hz : 0<s.1) (hw : 0<s.2) (k : Nat) :
    0 < (orbit s k).1 ∧ 0 < (orbit s k).2 := by
  induction k with
  | zero => exact ⟨hz,hw⟩
  | succ k ih => simp only [orbit,step]; omega

theorem sizes_increase (s : Int × Int) (hz : 0<s.1) (hw : 0<s.2) (k : Nat) :
    size (orbit s k) < size (orbit s (k+1)) := by
  have h := positive_orbit s hz hw k
  simp only [size,orbit,step]
  omega

theorem odd_orbit (s : Int × Int) (hz : s.1%2=1) (hw : s.2%2=1) (k : Nat) :
    (orbit s k).1%2=1 ∧ (orbit s k).2%2=1 := by
  induction k with
  | zero => exact ⟨hz,hw⟩
  | succ k ih => simp only [orbit,step]; omega

#print axioms slow_norm
#print axioms fast_norm
#print axioms sizes_increase
#print axioms odd_orbit

def twiceGap (l m : Int) := 2*(l*(l+1))-m*(m-1)
def leftTail (s : Int × Int) := (s.2-1)/2
def halfSpan (s : Int × Int) := (s.1+1)/2

theorem norm_gap (l m : Int) :
    norm (2*m-1) (2*l+1) = -1-4*twiceGap l m := by
  simp only [norm,twiceGap,two,four,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
             Int.one_mul,Int.mul_one]
  omega

theorem reconstructed (s : Int × Int) (hz : s.1%2=1) (hw : s.2%2=1) :
    norm s.1 s.2 = -1-4*twiceGap (leftTail s) (halfSpan s) := by
  have z : 2*halfSpan s-1=s.1 := by unfold halfSpan; omega
  have w : 2*leftTail s+1=s.2 := by unfold leftTail; omega
  simpa only [z,w] using norm_gap (leftTail s) (halfSpan s)

theorem gap_sequences (k : Nat) :
    let s := orbit (7,5) k
    let f := orbit (21,15) k
    twiceGap (leftTail s) (halfSpan s) = 0 ∧
    twiceGap (leftTail f) (halfSpan f) = 2 := by
  dsimp only
  have os := odd_orbit (7,5) (by decide) (by decide) k
  have ofast := odd_orbit (21,15) (by decide) (by decide) k
  have rs := reconstructed _ os.1 os.2
  have rf := reconstructed _ ofast.1 ofast.2
  have sn := slow_norm k
  have fnorm := fast_norm k
  omega

#print axioms gap_sequences
end Pell
