import Coverage
import Case6_00
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row6_0 : upto (fun j => part 6 L6 0 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 0 j = true))) bound6_0_0)
private theorem row6_1 : upto (fun j => part 6 L6 1 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 1 j = true))) bound6_1_0)
private theorem row6_2 : upto (fun j => part 6 L6 2 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 2 j = true))) bound6_2_0)
private theorem row6_3 : upto (fun j => part 6 L6 3 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 3 j = true))) bound6_3_0)
private theorem row6_4 : upto (fun j => part 6 L6 4 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 4 j = true))) bound6_4_0)
private theorem row6_5 : upto (fun j => part 6 L6 5 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 5 j = true))) bound6_5_0)
private theorem row6_6 : upto (fun j => part 6 L6 6 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 6 j = true))) bound6_6_0)
private theorem row6_7 : upto (fun j => part 6 L6 7 j = true) 1 :=
  (grow (empty (f := (fun j => part 6 L6 7 j = true))) bound6_7_0)
theorem census6 : covers 6 L6 := by
  apply cover (m:=10) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 6 L6 i j = true) ((10-3-i)/16+1)))) row6_0) row6_1) row6_2) row6_3) row6_4) row6_5) row6_6) row6_7)
end Packed
