import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S637
def step (n i : Nat) (b : Bool) := if b then (i+1)%n else (i+n-1)%n
def stepBy (n : Nat) (b : Bool) (i : Nat) := step n i b
def orbitOK (n : Nat) := (List.range n).all fun i =>
 [false,true].all fun b => decide ((List.range n).foldl (fun z _ => stepBy n b z) i=i)
theorem small : orbitOK 3=true ∧ orbitOK 4=true := by decide +kernel
theorem consistent (s t : Bool) (h : (!s)≠t) : s=t := by
  cases s <;> cases t <;> simp_all
theorem missing (a b c e : Int) (x : a≤1) (y : b≤1)
    (v : 3*a+4*b+5*c≤57) (z : e=a+b+c) : e≤12 := by omega
theorem filling (f c : Int) (h : 57≤f+2*c) (k : c≤12) : 33≤f := by omega
theorem nineteen (r f : Int) (b : r≤3*f) (c : f≤19)
    (d : r≤56 → False) (e : r=57 → 33≤f) : False := by
  by_cases h : r≤56
  · exact d h
  · have x:=e (by omega)
    omega
theorem addVertex (v f k : Int) (a : v≤f+2) (b : k≤1) : v+k≤f+1+2 := by omega
theorem sparseOdd (n v : Int) (k : n%2=1) (t : v%2=n%2)
    (p : 0≤v) : 1≤v := by omega
theorem evenFour : (0+4)%4=0 ∧ (1+4)%4=1 ∧ (2+4)%4=2 ∧ (3+4)%4=3 := by decide
#print axioms small
#print axioms consistent
#print axioms missing
#print axioms filling
#print axioms nineteen
#print axioms addVertex
#print axioms sparseOdd
#print axioms evenFour
end S637
