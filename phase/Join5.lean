import Coverage
import Case5_00
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row5_0 : upto (fun j => part 5 L5 0 j = true) 1 :=
  (grow (empty (f := (fun j => part 5 L5 0 j = true))) bound5_0_0)
private theorem row5_1 : upto (fun j => part 5 L5 1 j = true) 1 :=
  (grow (empty (f := (fun j => part 5 L5 1 j = true))) bound5_1_0)
private theorem row5_2 : upto (fun j => part 5 L5 2 j = true) 1 :=
  (grow (empty (f := (fun j => part 5 L5 2 j = true))) bound5_2_0)
private theorem row5_3 : upto (fun j => part 5 L5 3 j = true) 1 :=
  (grow (empty (f := (fun j => part 5 L5 3 j = true))) bound5_3_0)
theorem census5 : covers 5 L5 := by
  apply cover (m:=6) (by decide) (by decide)
  exact (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 5 L5 i j = true) ((6-3-i)/16+1)))) row5_0) row5_1) row5_2) row5_3)
end Packed
