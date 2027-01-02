import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
namespace C907

-- e=0 uses the unmodified submatrix and e=1 allows a disjoint matching.
def weight (e a : Nat) : Nat :=
  let w := if e=0 then
    [0,0,0,0,0,121,259,378,483,1000,960,970,978,985,990,995] else
    [0,0,0,0,0,0,0,0,26,122,207,283,353,418,806,956]
  w[a-1]?.getD 1000

def K (e : Nat) := if e=0 then 111800 else 37950
def g (e : Nat) := if e=0 then 425 else 115
def t (e : Nat) := if e=0 then 27 else 51
def beta (e : Nat) := g e*(t e-1)
def need (e a : Nat) := (K e+a-1)/a+beta e

def factor (b z : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => factor b z n*(b*(n+1)+z)

-- Exact floor of the weighted probability charge per oriented incidence.
def pay (e a b : Nat) :=
  let v := factor b 0 a
  let r := factor b 1 a
  let s := factor b 2 a
  let u := factor b 3 a
  let y := factor b 4 a
  let den := if e=0 then r else 6*r*s*u*y
  let num := if e=0 then r-v else
    r*s*u*y+6*v*s*u*y+8*v*r*s*y-(12*v*r*u*y+3*v*r*s*u)
  let w := weight e a
  let d := a+e+1
  1000*((1000-w)*den+w*num*d)/(a*den*d)

def check (e a b : Nat) := decide (need e a + need e b ≤
  pay e a b + pay e b a + g e*(a+b))

def scan (n : Nat) := (List.range 57).all fun j =>
  (List.range (j+1)).all fun i => check n (j+1) (i+1)

theorem exactScan : scan 0 = true ∧ scan 1 = true := by decide +kernel


theorem half {e a b : Nat} (h : e≤1) (p : 1≤b) (q : b≤a) (r : a≤57) :
    check e a b=true := by
  have z : scan e=true := by
    rcases show e=0 ∨ e=1 by omega with i|i
    · rw [i]; exact exactScan.1
    · rw [i]; exact exactScan.2
  unfold scan at z
  have u := List.all_eq_true.mp z (a-1) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (b-1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (show 1≤a by omega),Nat.sub_add_cancel p] using v

theorem price {e a b : Nat} (h : e≤1) (pa : 1≤a) (pb : 1≤b) (qa : a≤57) (qb : b≤57) :
    need e a+need e b≤pay e a b+pay e b a+g e*(a+b) := by
  by_cases w : b≤a
  · exact of_decide_eq_true (half h pb w qa)
  · have u := of_decide_eq_true (show decide (need e b+need e a≤
      pay e b a+pay e a b+g e*(b+a))=true from half h pa (by omega) qb)
    rw [Nat.add_comm b a] at u
    omega

-- A mate can create at most one more winner when moved behind x.
-- The reciprocal selection weight changes by a factor of at most two.
theorem priority (before after : Nat) (alive : 1≤before) (gain : after≤before+1) :
    after≤2*before := by omega

theorem funds {e a : Nat} (ha : 0<a) :
    K e+beta e*a≤a*need e a := by
  have p := Nat.mod_lt (K e+a-1) ha
  have q := Nat.mod_add_div (K e+a-1) a
  unfold need
  rw [Nat.mul_add,Nat.mul_comm a (beta e)]
  omega

end C907
#print axioms C907.exactScan
#print axioms C907.half
#print axioms C907.price
#print axioms C907.priority
#print axioms C907.funds

