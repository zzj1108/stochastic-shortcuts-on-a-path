import Coverage
import Case4_00
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row4_0 : upto (fun j => part 4 L4 0 j = true) 1 :=
  (grow (empty (f := (fun j => part 4 L4 0 j = true))) bound4_0_0)
theorem census4 : covers 4 L4 := by
  apply cover (m:=3) (by decide) (by decide)
  exact (grow (empty (f := (fun i => upto (fun j => part 4 L4 i j = true) ((3-3-i)/16+1)))) row4_0)
end Packed
