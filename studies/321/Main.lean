import Std
namespace Study321
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
def viable (n k l : Nat) : Bool := Id.run do
 if n==57 && k%2 != 0 then return false
 if n==56 && (k<4 || k>52 || k%3 != 1) then return false
 let t := k*(k-1-l)
 let q := n-1-k
 if t%q != 0 then return false
 let m := t/q
 if m>k then return false
 let a : Int := 57-2*((k:Int)-l)
 let b := 2*(k-m)
 if a<4 || a>52 || a%3 != 1 || b<4 || b>52 || b%3 != 1 then return false
 let x := (l:Int)-m
 let d := x*x+4*((k:Int)-m)
 let z := 2*(k:Int)+((n:Int)-1)*x
 return (List.range n).any fun f => d*(2*(f:Int)-((n:Int)-1))^2 == z*z
def scan (n : Nat) := (List.range (n-1)).flatMap fun k =>
 ((List.range k).filter fun l => viable n k l).map fun l => (k,l)
theorem noTwo : scan 57 = [] := by decide +kernel
theorem rooted : scan 56 = [(10,0)] := by decide +kernel
theorem witness : 56+280+1260=57*56/2 ∧ 57-2*(10-0)=37 ∧ 2*(10-2)=16 := by decide
#print axioms noTwo
#print axioms rooted
#print axioms witness
end Study321
