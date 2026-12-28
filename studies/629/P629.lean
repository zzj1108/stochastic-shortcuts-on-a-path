import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S629
def bit (n i j : Nat) := n.testBit (3*i+j)
def mixed (n : Nat) := (List.range 3).all fun i => (List.range 3).all fun j =>
  !(bit n i j ^^ bit n i 0 ^^ bit n 0 j ^^ bit n 0 0)
def count (n : Nat) := ((List.range 9).filter (fun i => n.testBit i)).length
def forks (n : Nat) := ((List.range 3).map fun i =>
  let k:=((List.range 3).filter (fun j => bit n i j)).length
  k*(k-1)/2).sum
def transpose (n : Nat) := ((List.range 9).map fun i =>
  if bit n (i%3) (i/3) then 2^i else 0).sum
def valid (n : Nat) := !mixed n || decide (count n ≤ 2*(forks n + forks (transpose n)))
theorem nine : (List.range 512).all valid=true := by decide +kernel
theorem check (n : Nat) (a : n<512) (b : mixed n=true) :
    count n≤2*(forks n+forks (transpose n)) := by
  have u:=List.all_eq_true.mp nine n (List.mem_range.mpr a)
  simpa [valid,b] using u
theorem size (v c : Int) (h : 1520≤v-c) (hc : 1≤c) : 1521≤v := by omega
theorem mixing (s t err edges : Int) (hs : 1521≤s) (ht : 1521≤t)
    (he : 3250*edges≥57*(s*t)-3250*err) (bound : err≤13000) :
    27500≤edges := by
  have u:=Int.mul_le_mul_of_nonneg_left ht (show 0≤s by omega)
  omega
theorem contradiction (cross same m : Int) (x : cross≤12*760)
    (y : same≤6*760) (z : m≤cross+same) (l : 27500≤m) : False := by omega
theorem final (n : Int) (r : 1520≤2*n) (e : n=760 → False) : 761≤n := by
  by_cases a : n=760
  · exact False.elim (e a)
  · omega
theorem lone (a b c d e : Bool) (t : a=true) (u : b=false) (v : c=false)
    (q : (a ^^ b ^^ c ^^ d)=false) (w : (a ^^ b ^^ c ^^ e)=false) :
    d=true ∧ e=true := by
  subst a b c
  cases d <;> cases e <;> simp_all
#print axioms lone
#print axioms nine
#print axioms check
#print axioms size
#print axioms mixing
#print axioms contradiction
#print axioms final
end S629
