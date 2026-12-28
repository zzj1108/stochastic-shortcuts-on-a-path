import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S636
theorem missing (n v d c : Int) (a : c≤v-2+d-1) (b : n+c=56) :
    59-v-d≤n := by omega
theorem weighted (m d v : Int) (x : 2≤d) (a : 59-v-d≤m) (b : 0≤m) :
    2*(59-v-d)≤d*m := by
  have u:=Int.mul_le_mul_of_nonneg_right x b
  omega
theorem point (s v d : Int) (a : 59-v-d≤s) (b : d≤v-1) (c : v≤29) :
    2≤s := by omega
theorem range : (List.range 54).all (fun i => decide (168≤(i+3)*(59-(i+3))))=true := by decide +kernel
theorem interval (v : Nat) (lo : 3≤v) (hi : v≤56) : 168≤v*(59-v) := by
  have r:=List.all_eq_true.mp range (v-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at r
  exact of_decide_eq_true r
theorem lower (u r m z : Int) (a : 2*u≥m) (b : m≥2*z-4*r)
    (c : 168≤z) (d : r≤56) : 56≤u := by omega
theorem threshold (u r p : Int) (a : 56≤u) (b : u≤1620*p)
    (v : r≤56) : 1≤p ∧ r≤56 := by omega
theorem near (v r z : Nat) (a : 3≤v) (b : v≤r) (c : r=57)
    (h : v*(59-v)≤2*r+z) (e : z=0) : v=57 := by
  by_cases k : v≤56
  · have u:=interval v a k
    omega
  · omega
theorem zeroBound (v d : Int) (s : 59-v-d≤0) (x : v=57) (y : d≤2) : d=2 := by omega
#print axioms missing
#print axioms weighted
#print axioms point
#print axioms range
#print axioms interval
#print axioms lower
#print axioms threshold
#print axioms near
#print axioms zeroBound
end S636
