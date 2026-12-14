import Coverage
import Case11_00
import Case11_01
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row11_0 : upto (fun j => part 11 L11 0 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 0 j = true))) bound11_0_0) bound11_0_1) bound11_0_2)
private theorem row11_1 : upto (fun j => part 11 L11 1 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 1 j = true))) bound11_1_0) bound11_1_1) bound11_1_2)
private theorem row11_2 : upto (fun j => part 11 L11 2 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 2 j = true))) bound11_2_0) bound11_2_1) bound11_2_2)
private theorem row11_3 : upto (fun j => part 11 L11 3 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 3 j = true))) bound11_3_0) bound11_3_1) bound11_3_2)
private theorem row11_4 : upto (fun j => part 11 L11 4 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 4 j = true))) bound11_4_0) bound11_4_1) bound11_4_2)
private theorem row11_5 : upto (fun j => part 11 L11 5 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 5 j = true))) bound11_5_0) bound11_5_1) bound11_5_2)
private theorem row11_6 : upto (fun j => part 11 L11 6 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 6 j = true))) bound11_6_0) bound11_6_1) bound11_6_2)
private theorem row11_7 : upto (fun j => part 11 L11 7 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 7 j = true))) bound11_7_0) bound11_7_1) bound11_7_2)
private theorem row11_8 : upto (fun j => part 11 L11 8 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 8 j = true))) bound11_8_0) bound11_8_1) bound11_8_2)
private theorem row11_9 : upto (fun j => part 11 L11 9 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 9 j = true))) bound11_9_0) bound11_9_1) bound11_9_2)
private theorem row11_10 : upto (fun j => part 11 L11 10 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 11 L11 10 j = true))) bound11_10_0) bound11_10_1) bound11_10_2)
private theorem row11_11 : upto (fun j => part 11 L11 11 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 11 j = true))) bound11_11_0) bound11_11_1)
private theorem row11_12 : upto (fun j => part 11 L11 12 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 12 j = true))) bound11_12_0) bound11_12_1)
private theorem row11_13 : upto (fun j => part 11 L11 13 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 13 j = true))) bound11_13_0) bound11_13_1)
private theorem row11_14 : upto (fun j => part 11 L11 14 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 14 j = true))) bound11_14_0) bound11_14_1)
private theorem row11_15 : upto (fun j => part 11 L11 15 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 15 j = true))) bound11_15_0) bound11_15_1)
private theorem row11_16 : upto (fun j => part 11 L11 16 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 16 j = true))) bound11_16_0) bound11_16_1)
private theorem row11_17 : upto (fun j => part 11 L11 17 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 17 j = true))) bound11_17_0) bound11_17_1)
private theorem row11_18 : upto (fun j => part 11 L11 18 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 18 j = true))) bound11_18_0) bound11_18_1)
private theorem row11_19 : upto (fun j => part 11 L11 19 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 19 j = true))) bound11_19_0) bound11_19_1)
private theorem row11_20 : upto (fun j => part 11 L11 20 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 20 j = true))) bound11_20_0) bound11_20_1)
private theorem row11_21 : upto (fun j => part 11 L11 21 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 21 j = true))) bound11_21_0) bound11_21_1)
private theorem row11_22 : upto (fun j => part 11 L11 22 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 22 j = true))) bound11_22_0) bound11_22_1)
private theorem row11_23 : upto (fun j => part 11 L11 23 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 23 j = true))) bound11_23_0) bound11_23_1)
private theorem row11_24 : upto (fun j => part 11 L11 24 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 24 j = true))) bound11_24_0) bound11_24_1)
private theorem row11_25 : upto (fun j => part 11 L11 25 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 25 j = true))) bound11_25_0) bound11_25_1)
private theorem row11_26 : upto (fun j => part 11 L11 26 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 11 L11 26 j = true))) bound11_26_0) bound11_26_1)
private theorem row11_27 : upto (fun j => part 11 L11 27 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 27 j = true))) bound11_27_0)
private theorem row11_28 : upto (fun j => part 11 L11 28 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 28 j = true))) bound11_28_0)
private theorem row11_29 : upto (fun j => part 11 L11 29 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 29 j = true))) bound11_29_0)
private theorem row11_30 : upto (fun j => part 11 L11 30 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 30 j = true))) bound11_30_0)
private theorem row11_31 : upto (fun j => part 11 L11 31 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 31 j = true))) bound11_31_0)
private theorem row11_32 : upto (fun j => part 11 L11 32 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 32 j = true))) bound11_32_0)
private theorem row11_33 : upto (fun j => part 11 L11 33 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 33 j = true))) bound11_33_0)
private theorem row11_34 : upto (fun j => part 11 L11 34 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 34 j = true))) bound11_34_0)
private theorem row11_35 : upto (fun j => part 11 L11 35 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 35 j = true))) bound11_35_0)
private theorem row11_36 : upto (fun j => part 11 L11 36 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 36 j = true))) bound11_36_0)
private theorem row11_37 : upto (fun j => part 11 L11 37 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 37 j = true))) bound11_37_0)
private theorem row11_38 : upto (fun j => part 11 L11 38 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 38 j = true))) bound11_38_0)
private theorem row11_39 : upto (fun j => part 11 L11 39 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 39 j = true))) bound11_39_0)
private theorem row11_40 : upto (fun j => part 11 L11 40 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 40 j = true))) bound11_40_0)
private theorem row11_41 : upto (fun j => part 11 L11 41 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 41 j = true))) bound11_41_0)
private theorem row11_42 : upto (fun j => part 11 L11 42 j = true) 1 :=
  (grow (empty (f := (fun j => part 11 L11 42 j = true))) bound11_42_0)
theorem census11 : covers 11 L11 := by
  apply cover (m:=45) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 11 L11 i j = true) ((45-3-i)/16+1)))) row11_0) row11_1) row11_2) row11_3) row11_4) row11_5) row11_6) row11_7) row11_8) row11_9) row11_10) row11_11) row11_12) row11_13) row11_14) row11_15) row11_16) row11_17) row11_18) row11_19) row11_20) row11_21) row11_22) row11_23) row11_24) row11_25) row11_26) row11_27) row11_28) row11_29) row11_30) row11_31) row11_32) row11_33) row11_34) row11_35) row11_36) row11_37) row11_38) row11_39) row11_40) row11_41) row11_42)
end Packed
