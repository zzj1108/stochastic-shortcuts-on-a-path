import Coverage
import Case8_00
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row8_0 : upto (fun j => part 8 L8 0 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 8 L8 0 j = true))) bound8_0_0) bound8_0_1)
private theorem row8_1 : upto (fun j => part 8 L8 1 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 8 L8 1 j = true))) bound8_1_0) bound8_1_1)
private theorem row8_2 : upto (fun j => part 8 L8 2 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 8 L8 2 j = true))) bound8_2_0) bound8_2_1)
private theorem row8_3 : upto (fun j => part 8 L8 3 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 3 j = true))) bound8_3_0)
private theorem row8_4 : upto (fun j => part 8 L8 4 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 4 j = true))) bound8_4_0)
private theorem row8_5 : upto (fun j => part 8 L8 5 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 5 j = true))) bound8_5_0)
private theorem row8_6 : upto (fun j => part 8 L8 6 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 6 j = true))) bound8_6_0)
private theorem row8_7 : upto (fun j => part 8 L8 7 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 7 j = true))) bound8_7_0)
private theorem row8_8 : upto (fun j => part 8 L8 8 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 8 j = true))) bound8_8_0)
private theorem row8_9 : upto (fun j => part 8 L8 9 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 9 j = true))) bound8_9_0)
private theorem row8_10 : upto (fun j => part 8 L8 10 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 10 j = true))) bound8_10_0)
private theorem row8_11 : upto (fun j => part 8 L8 11 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 11 j = true))) bound8_11_0)
private theorem row8_12 : upto (fun j => part 8 L8 12 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 12 j = true))) bound8_12_0)
private theorem row8_13 : upto (fun j => part 8 L8 13 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 13 j = true))) bound8_13_0)
private theorem row8_14 : upto (fun j => part 8 L8 14 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 14 j = true))) bound8_14_0)
private theorem row8_15 : upto (fun j => part 8 L8 15 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 15 j = true))) bound8_15_0)
private theorem row8_16 : upto (fun j => part 8 L8 16 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 16 j = true))) bound8_16_0)
private theorem row8_17 : upto (fun j => part 8 L8 17 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 17 j = true))) bound8_17_0)
private theorem row8_18 : upto (fun j => part 8 L8 18 j = true) 1 :=
  (grow (empty (f := (fun j => part 8 L8 18 j = true))) bound8_18_0)
theorem census8 : covers 8 L8 := by
  apply cover (m:=21) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 8 L8 i j = true) ((21-3-i)/16+1)))) row8_0) row8_1) row8_2) row8_3) row8_4) row8_5) row8_6) row8_7) row8_8) row8_9) row8_10) row8_11) row8_12) row8_13) row8_14) row8_15) row8_16) row8_17) row8_18)
end Packed
