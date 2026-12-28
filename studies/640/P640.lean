import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S640
def neighbors : List (List Nat) :=
  [[7,8,9],[5,6,9],[4,6,8],[3,5,7],[2,3,9],[1,3,8],[1,2,7],[0,3,6],[0,2,5],[0,1,4]]
def num (b : Nat) (L : List Nat) := (L.filter (fun i => b.testBit i)).length
def closed (b : Nat) := (List.range 10).all fun i =>
  b.testBit i || decide (num b (neighbors[i]?.getD []) ≤ 1)
def cap (b : Nat) := !closed b ||
  (decide (num b (List.range 10)≤5) &&
  (!b.testBit 0 || (decide (num b [1,2,3,4,5,6]≤2) &&
    (decide (num b [7,8,9]≤2) || decide (num b [1,2,3,4,5,6]=0)))))
theorem allMasks : (List.range 1023).all cap = true := by decide +kernel
theorem proper (b : Nat) (h : b<1023) : cap b=true :=
  List.all_eq_true.mp allMasks b (List.mem_range.mpr h)
def admissible (t k : Nat) := decide (1≤t ∧ 2≤k ∧ k%2=0 ∧ k≤6*t ∧
    (t=1 → k=6) ∧ (t=2 → k≥8))
def test (t k : Nat) := !(admissible t k) || decide (312≤t*max (k+1) (k*(58-k)))
theorem smallTable : (List.range 10).all (fun t => (List.range 55).all (test t))=true := by
  decide +kernel
theorem expand (k : Nat) (p : 2≤k) : 57≤max (k+1) (k*(58-k)) := by
  by_cases x : k<56
  · have a : (List.range 56).all (fun i => decide (i<2 ∨ 57≤i*(58-i)))=true := by decide +kernel
    have r:=of_decide_eq_true (List.all_eq_true.mp a k (List.mem_range.mpr x))
    omega
  · omega
theorem large (k t : Nat) (h : 10≤t) (b : 2≤k) : 312≤t*max (k+1) (k*(58-k)) := by
  have q:=Nat.mul_le_mul h (expand k b)
  omega
theorem cost (t k u p : Nat) (a : admissible t k=true)
    (b : max (k+1) (k*(58-k))≤u) (c : t*u≤10*p) : 32≤p := by
  have l : 312≤t*max (k+1) (k*(58-k)) := by
    by_cases m : 10≤t
    · apply large k t m
      simp [admissible] at a
      omega
    · have g:=a
      simp [admissible] at g
      have d:=List.all_eq_true.mp (List.all_eq_true.mp smallTable t (List.mem_range.mpr
        (by omega))) k (List.mem_range.mpr (by omega))
      simpa [test,a] using d
  have z:=Nat.mul_le_mul_left t b
  omega
theorem cover (x y z : Int) (a : x≤2) (b : y≤2) (c : z≤2) (d : 6≤x+y+z) :
    x=2 ∧ y=2 ∧ z=2 := by omega
theorem force (r t : Int) (a : 0<t) (b : t%2=0) (c : t=2 → r=6)
    (d : r≤2) : 4≤t := by
  by_cases h : t=2
  · have k:=c h
    omega
  · omega
theorem noFour (j : Int) (a : 4-j=0) (b : 2*j=16) : False := by omega
theorem high (t v : Int) (h : 6*v≤t) : t≤3*(t-4*v) := by omega
theorem budget (s h l x p : Int) (n : h+l=s) (capL : l≤4*x) (lower : 6*h≤x)
    (copies : 10*p=4*l+x) : 102*s≤250*p := by omega
theorem global (p s a : Int) (base : 57≤s+a) (bound : 102*s≤250*p)
    (clear : a=0) : 24≤p := by omega
theorem gap (p r : Int) (z : r=0 → 24≤p) (a : r≠0 → 32≤p) : 24≤p := by
  by_cases h : r=0
  · exact z h
  · have k:=a h
    omega
#print axioms allMasks
#print axioms proper
#print axioms smallTable
#print axioms expand
#print axioms large
#print axioms cost
#print axioms cover
#print axioms force
#print axioms noFour
#print axioms high
#print axioms budget
#print axioms global
#print axioms gap
end S640
