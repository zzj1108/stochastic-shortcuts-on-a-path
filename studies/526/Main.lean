import Std
namespace Study526

theorem gain (n : Int) (h : n≤ -1) : n+2≤n*n := by
  have p := Int.mul_nonneg (show 0≤ -n-1 by omega) (show 0≤ -n-1 by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,Int.neg_neg] at p
  omega
theorem sign (q v : Int) (l : 5≤q) (a : v=4*q-1) :
    15*v-4*(q*v)+32<0 := by
  have x := Int.mul_le_mul_of_nonneg_right l (show 0≤v by omega)
  omega
theorem pair (b h u t : Int) (p : b<0) (a : u≥2*h+4)
    (y : t≤2*b+4+2*h-u) : t<0 := by omega
theorem strict (scaled q : Int) (h : 0<scaled)
    (a : scaled ≤ 8*(4*q-1)-8*(4*q-1)) : False := by omega

-- audit
#print axioms gain
#print axioms sign
#print axioms pair
#print axioms strict
end Study526
