import JointGain
set_option autoImplicit false
namespace Shortcuts

-- Both central span families, including their algebraic continuation outside
-- the station interval. At admissible indices the values are six times a gain.
def oddScore (t j : Int) :=
  6*(t*t*(2*j)+(t+t)*(j*(j+1)))+2*j*(j+1)*(j+2)
def evenScore (t j : Int) :=
  6*(t*(t+1)*(2*j-1)+(t+t+1)*(j*j))+j*(j+1)*(2*j+1)

private theorem i2 (x : Int) : 2*x=x+x := by omega
private theorem i3 (x : Int) : 3*x=x+x+x := by omega
private theorem i6 (x : Int) : 6*x=x+x+x+x+x+x := by omega
private theorem i2r (x : Int) : x*2=x+x := by omega
private theorem i3r (x : Int) : x*3=x+x+x := by omega
private theorem i6r (x : Int) : x*6=x+x+x+x+x+x := by omega
private theorem i4 (x : Int) : 4*x=x+x+x+x := by omega
private theorem i4r (x : Int) : x*4=x+x+x+x := by omega
private theorem i24 (x : Int) : 24*x=6*x+6*x+6*x+6*x := by omega
private theorem i24r (x : Int) : x*24=6*x+6*x+6*x+6*x := by omega

macro "intPoly" : tactic => `(tactic|(
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.natCast_add,Int.natCast_mul,
    Int.natCast_succ,Int.natCast_one,i2,i3,i4,i6,i24,i2r,i3r,i4r,i6r,i24r] at *
  <;> (try simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at *)
  <;> omega))

def rowScore (even : Bool) (s j : Int) :=
  if even then evenScore (s-j) j else oddScore (s-j) j

theorem adjacent_rank (ev : Bool) (s j : Int) :
    rowScore ev s (j+1)-rowScore ev s j =
    6*(Pell.twiceGap (s-j) j-(if ev then j else 2*s)) := by
  cases ev <;> simp only [rowScore,Bool.false_eq_true,↓reduceIte,evenScore,oddScore,Pell.twiceGap]
  all_goals intPoly

theorem gap_step (s j : Int) :
    Pell.twiceGap (s-(j+1)) (j+1) = Pell.twiceGap (s-j) j - 4*(s-j)-2*j := by
  unfold Pell.twiceGap; intPoly

private theorem decreasing_gap (s i k : Nat) (hk : i+k≤s) :
    Pell.twiceGap ((s : Int)-(i+k : Nat)) (i+k : Nat) ≤
    Pell.twiceGap ((s : Int)-(i : Int)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    have step := gap_step s ((i+k : Nat) : Int)
    rw [show i+(k+1)=(i+k)+1 by omega,Int.natCast_succ]
    omega

-- An explicitly linear lower bound for the loss on leaving the best span.
-- q is the odd center and u,v are the two even centers.
theorem span_separation (ev : Bool) (l m : Nat) (j : Nat)
    (hm : 3≤m) (hj : j≤l+m)
    (hgap : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2) :
    6*((min l m : Nat)-2 : Nat)*((m-j)+(j-m) : Nat) ≤
      rowScore ev (l+m : Nat) m - rowScore ev (l+m : Nat) j := by
  let s := l+m
  let w : Int := 6*((min l m : Nat)-2 : Nat)
  have identity : (s : Int) - (m : Int) = l := by dsimp [s]; omega
  have outstep (i : Nat) (lo : m≤i) (hi : i<s) :
      rowScore ev s (i+1 : Nat) ≤ rowScore ev s i-w := by
    have dg := decreasing_gap s m (i-m) (by omega)
    rw [show m+(i-m)=i by omega, identity] at dg
    have st := adjacent_rank ev s i
    rw [Int.natCast_succ]
    dsimp [w,s] at *
    have boundM := Nat.min_le_right l m
    have boundL := Nat.min_le_left l m
    cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at st <;> omega
  have instep (i : Nat) (lo : i<m) :
      rowScore ev s i ≤ rowScore ev s (i+1 : Nat)-w := by
    have dg := decreasing_gap s i (m-1-i) (by dsimp [s];omega)
    rw [show i+(m-1-i)=m-1 by omega] at dg
    have d1 := gap_step s ((m-1 : Nat) : Int)
    have pred : ((m-1 : Nat) : Int)+1=(m : Int) := by omega
    rw [pred,identity] at d1
    have st := adjacent_rank ev s i
    rw [Int.natCast_succ]
    dsimp [w,s] at *
    have boundM := Nat.min_le_right l m
    have boundL := Nat.min_le_left l m
    cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at st <;> omega
  have above (k : Nat) (hk : m+k≤s) :
      w*(k : Int)≤rowScore ev s m-rowScore ev s (m+k : Nat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pr := ih (by omega)
      have st := outstep (m+k) (by omega) (by omega)
      rw [show m+(k+1)=m+k+1 by omega]
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  have below (k : Nat) (hk : k≤m) :
      w*(k : Int)≤rowScore ev s m-rowScore ev s (m-k : Nat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pr := ih (by omega)
      have st := instep (m-(k+1)) (by omega)
      rw [show m-(k+1)+1=m-k by omega] at st
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]; omega
  change w*((m-j)+(j-m) : Nat) ≤ _
  by_cases h : m≤j
  · have ans := above (j-m) (by dsimp [s]; omega)
    simpa only [show m-j=0 by omega,Nat.zero_add,show m+(j-m)=j by omega] using
      (show w*((m-j)+(j-m) : Nat)≤rowScore ev s m-rowScore ev s (m+(j-m) : Nat) by
        simpa only [show m-j=0 by omega,Nat.zero_add] using ans)
  · have ans := below (m-j) (by omega)
    rw [show m-(m-j)=j by omega] at ans
    simpa only [show j-m=0 by omega,Nat.add_zero] using ans

#print axioms span_separation
end Shortcuts
