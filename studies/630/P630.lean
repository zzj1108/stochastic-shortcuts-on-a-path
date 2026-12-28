import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S630
theorem small (t b : Int) (ht : 1≤t) (h : b≤t-1) (w : 56≤b) :
    57≤t := by omega
theorem short (k a : Int) (h : k≤14) (x : a≤4*k) : a<57 := by omega
def bin (n k : Nat) := (List.range k).foldl (fun acc i => acc*(n-i)/(i+1)) 1
def ball (n : Nat) := ((List.range 8).map (bin n)).sum
theorem count : ball 381=222910374049964 := by decide +kernel
theorem logBound (r : Nat) (h : ball 381 ≤ 2^r) : 48≤r := by
  by_cases x : r≤47
  · have p:=Nat.pow_le_pow_right (show 0<2 by decide) x
    rw [count] at h
    omega
  · omega
theorem rankLoss (d f r t k p : Int) (x : 1520≤r+2*f) (y : k≤4*p)
    (z : r+t≤2*d+k) : 1520+t≤2*d+2*f+4*p := by omega
theorem support (g u r : Int) (x : 1520≤r) (v : r+1≤u)
    (y : u≤4*g) : 381≤g := by omega
theorem positive (p d t : Int) (h : 1520+t≤2*d+4*p)
    (g : 48≤t) (u : d≤783) : 1≤p := by omega
theorem threshold (p d t : Int) (h : 1520+t≤2*d+4*p)
    (g : 48≤t) : 784≤2*p+d := by omega
theorem kernelStep (v m w n : Int) (h : v≤m+w) (k : w+n≤v) :
    n≤m := by omega
#print axioms small
#print axioms short
#print axioms count
#print axioms logBound
#print axioms rankLoss
#print axioms support
#print axioms positive
#print axioms threshold
#print axioms kernelStep
end S630
