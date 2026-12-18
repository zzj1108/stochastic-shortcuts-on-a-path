import Chain16
import Sort17
import Support17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
theorem all_open17 {w : Trio} (v : w∈box 3) : 7674/10^5≤U w := by
  obtain ⟨a,b,c,d,e,f,l,i,j,h,m,n,r,g⟩:=sortedSix17 v
  have t:=fused16 l i j h m n r g
  have q:=six17 l i j h m n r
  apply le_trans _ t
  rw [straight_area]
  apply le_trans q
  apply le_of_eq
  unfold tails17 gap17 part gain
  ring

#print axioms all_open17
end
end LimitPath
