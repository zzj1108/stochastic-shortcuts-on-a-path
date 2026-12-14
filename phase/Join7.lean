import Coverage
import Case7_00
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row7_0 : upto (fun j => part 7 L7 0 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 0 j = true))) bound7_0_0)
private theorem row7_1 : upto (fun j => part 7 L7 1 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 1 j = true))) bound7_1_0)
private theorem row7_2 : upto (fun j => part 7 L7 2 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 2 j = true))) bound7_2_0)
private theorem row7_3 : upto (fun j => part 7 L7 3 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 3 j = true))) bound7_3_0)
private theorem row7_4 : upto (fun j => part 7 L7 4 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 4 j = true))) bound7_4_0)
private theorem row7_5 : upto (fun j => part 7 L7 5 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 5 j = true))) bound7_5_0)
private theorem row7_6 : upto (fun j => part 7 L7 6 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 6 j = true))) bound7_6_0)
private theorem row7_7 : upto (fun j => part 7 L7 7 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 7 j = true))) bound7_7_0)
private theorem row7_8 : upto (fun j => part 7 L7 8 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 8 j = true))) bound7_8_0)
private theorem row7_9 : upto (fun j => part 7 L7 9 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 9 j = true))) bound7_9_0)
private theorem row7_10 : upto (fun j => part 7 L7 10 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 10 j = true))) bound7_10_0)
private theorem row7_11 : upto (fun j => part 7 L7 11 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 11 j = true))) bound7_11_0)
private theorem row7_12 : upto (fun j => part 7 L7 12 j = true) 1 :=
  (grow (empty (f := (fun j => part 7 L7 12 j = true))) bound7_12_0)
theorem census7 : covers 7 L7 := by
  apply cover (m:=15) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 7 L7 i j = true) ((15-3-i)/16+1)))) row7_0) row7_1) row7_2) row7_3) row7_4) row7_5) row7_6) row7_7) row7_8) row7_9) row7_10) row7_11) row7_12)
end Packed
