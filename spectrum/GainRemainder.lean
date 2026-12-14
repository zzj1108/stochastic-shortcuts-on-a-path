import Potential
set_option autoImplicit false
namespace Shortcuts
theorem gain_remainder {n : Nat} (a b : Fin n) (hj : a.val+1<b.val) :
    let k := b.val-a.val
    let r := n-1-b.val
    let u : Int := (a.val : Int)-(r : Int)
    let z := 24*(singleGain a b : Int)+6*((k : Int)-1)*u*u-pot n k
    z=2*(k:Int)-(if k%2=0 then 0 else 3*(2*(n:Int)-k-1)) := by
  let k := b.val-a.val; let r := n-1-b.val; let j := k/2
  have sb := b.isLt
  have hk : 2≤k := by dsimp [k];omega
  have tail : (n : Int)-1-(k : Int) = (a.val : Int)+(r : Int) := by dsimp [k,r];omega
  have sub : ((k-1 : Nat) : Int)=(k : Int)-1 := by omega
  have jpos : 0<j := by dsimp [j];omega
  have sg := singleGain_formula a b (by change a.val≤b.val;omega)
  change singleGain a b=a.val*r*(k-1)+(a.val+r)*wing k+interior k at sg
  have ic := congrArg (fun z : Nat => (z : Int)) sg
  simp only [Int.natCast_add,Int.natCast_mul,sub] at ic
  dsimp only
  change 24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-pot n k =
    2*(k:Int)-(if k%2=0 then 0 else 3*(2*(n:Int)-k-1))
  unfold pot;rw [tail]
  by_cases parity : k%2=0
  · have kj : k=2*j := by dsimp [j];omega
    have eh := congrArg (fun z : Nat => (z : Int)) (inner_even j)
    rw [kj,wings_even] at ic
    have exactEq : 24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-
        (6*((k : Int)-1)*(a.val+r)*(a.val+r)+6*(a.val+r)*k*k+(k : Int)*k*k+3*(k : Int)*k)=2*k := by
      rw [kj];intPoly
    rw [exactEq,if_pos parity];omega
  · have kj : k=2*j+1 := by dsimp [j];omega
    have oh := congrArg (fun z : Nat => (z : Int)) (inner_odd j)
    rw [kj,wings_odd] at ic
    have exactEq : 24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-
        (6*((k : Int)-1)*(a.val+r)*(a.val+r)+6*(a.val+r)*k*k+(k : Int)*k*k+3*(k : Int)*k)=
        -6*((a.val : Int)+r)-(k : Int)-3 := by
      rw [kj];intPoly
    rw [exactEq,if_neg parity];omega

#print axioms gain_remainder
end Shortcuts
