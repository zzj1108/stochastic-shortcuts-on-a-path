import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S625
def within (k : Int) := 1596-k*(57-k)
theorem minCut (k : Int) (a : 0≤k) (b : k≤57) : 784≤within k := by
  have ck : (List.range 58).all (fun i => decide (784 ≤ within i))=true := by decide +kernel
  have v := List.all_eq_true.mp ck k.toNat (List.mem_range.mpr (by omega))
  simpa [Int.toNat_of_nonneg a] using v
theorem errors (p a b e : Int) (ap : a≥0) (bp : b≥0)
    (tot : p+e+a-b=1540) (hp : p≥0) (odd : e%2=1) : 1≤p+a+b := by omega
theorem parityDecode (p a b e : Int) (tot : p+e+a-b=1540) :
    (p+a+b)%2=e%2 := by omega
theorem triangleBound (odd one three r : Int) (h : odd=one+three)
    (k : one+3*three≤55*r) : odd+2*three≤55*r := by omega
theorem localBound (p d r m : Int) (cnt : r≤3*p+d)
    (t : 784≤r+m) : 784-m-d≤3*p := by omega
theorem mainBound (p d r m : Int) (cnt : r≤30*p+3*d)
    (t : 2548000≤r+m) : 2548000-m-3*d≤30*p := by omega
theorem decodeGlobal (p d r : Int) (cnt : r≤30*p+3*d)
    (t : 2548000≤r) : 84934≤p ∨ d>0 := by omega
theorem threshold (p d r : Int) (cnt : r≤30*p+3*d)
    (t : 2548000≤r) (s : d≤849333) : 1≤p := by omega
theorem zeroCase (d r : Int) (cnt : r≤3*d) (t : 2548000≤r) :
    849334≤d := by omega
theorem sumWitness (L : List (Int × Int)) (h : ∀ a ∈ L, a.1 ≤ a.2) :
    (L.map Prod.fst).sum ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons v L ih =>
    have t:=ih (fun z hz => h z (by simp [hz]))
    have u:=h v (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega
#print axioms minCut
#print axioms errors
#print axioms parityDecode
#print axioms triangleBound
#print axioms localBound
#print axioms mainBound
#print axioms decodeGlobal
#print axioms threshold
#print axioms zeroCase
#print axioms sumWitness
end S625
