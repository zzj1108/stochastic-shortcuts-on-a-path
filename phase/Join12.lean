import Coverage
import Case12_00
import Case12_01
import Case12_02
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row12_0 : upto (fun j => part 12 L12 0 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 12 L12 0 j = true))) bound12_0_0) bound12_0_1) bound12_0_2) bound12_0_3)
private theorem row12_1 : upto (fun j => part 12 L12 1 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 12 L12 1 j = true))) bound12_1_0) bound12_1_1) bound12_1_2) bound12_1_3)
private theorem row12_2 : upto (fun j => part 12 L12 2 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 12 L12 2 j = true))) bound12_2_0) bound12_2_1) bound12_2_2) bound12_2_3)
private theorem row12_3 : upto (fun j => part 12 L12 3 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 12 L12 3 j = true))) bound12_3_0) bound12_3_1) bound12_3_2) bound12_3_3)
private theorem row12_4 : upto (fun j => part 12 L12 4 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 12 L12 4 j = true))) bound12_4_0) bound12_4_1) bound12_4_2) bound12_4_3)
private theorem row12_5 : upto (fun j => part 12 L12 5 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 5 j = true))) bound12_5_0) bound12_5_1) bound12_5_2)
private theorem row12_6 : upto (fun j => part 12 L12 6 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 6 j = true))) bound12_6_0) bound12_6_1) bound12_6_2)
private theorem row12_7 : upto (fun j => part 12 L12 7 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 7 j = true))) bound12_7_0) bound12_7_1) bound12_7_2)
private theorem row12_8 : upto (fun j => part 12 L12 8 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 8 j = true))) bound12_8_0) bound12_8_1) bound12_8_2)
private theorem row12_9 : upto (fun j => part 12 L12 9 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 9 j = true))) bound12_9_0) bound12_9_1) bound12_9_2)
private theorem row12_10 : upto (fun j => part 12 L12 10 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 10 j = true))) bound12_10_0) bound12_10_1) bound12_10_2)
private theorem row12_11 : upto (fun j => part 12 L12 11 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 11 j = true))) bound12_11_0) bound12_11_1) bound12_11_2)
private theorem row12_12 : upto (fun j => part 12 L12 12 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 12 j = true))) bound12_12_0) bound12_12_1) bound12_12_2)
private theorem row12_13 : upto (fun j => part 12 L12 13 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 13 j = true))) bound12_13_0) bound12_13_1) bound12_13_2)
private theorem row12_14 : upto (fun j => part 12 L12 14 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 14 j = true))) bound12_14_0) bound12_14_1) bound12_14_2)
private theorem row12_15 : upto (fun j => part 12 L12 15 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 15 j = true))) bound12_15_0) bound12_15_1) bound12_15_2)
private theorem row12_16 : upto (fun j => part 12 L12 16 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 16 j = true))) bound12_16_0) bound12_16_1) bound12_16_2)
private theorem row12_17 : upto (fun j => part 12 L12 17 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 17 j = true))) bound12_17_0) bound12_17_1) bound12_17_2)
private theorem row12_18 : upto (fun j => part 12 L12 18 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 18 j = true))) bound12_18_0) bound12_18_1) bound12_18_2)
private theorem row12_19 : upto (fun j => part 12 L12 19 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 19 j = true))) bound12_19_0) bound12_19_1) bound12_19_2)
private theorem row12_20 : upto (fun j => part 12 L12 20 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 12 L12 20 j = true))) bound12_20_0) bound12_20_1) bound12_20_2)
private theorem row12_21 : upto (fun j => part 12 L12 21 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 21 j = true))) bound12_21_0) bound12_21_1)
private theorem row12_22 : upto (fun j => part 12 L12 22 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 22 j = true))) bound12_22_0) bound12_22_1)
private theorem row12_23 : upto (fun j => part 12 L12 23 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 23 j = true))) bound12_23_0) bound12_23_1)
private theorem row12_24 : upto (fun j => part 12 L12 24 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 24 j = true))) bound12_24_0) bound12_24_1)
private theorem row12_25 : upto (fun j => part 12 L12 25 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 25 j = true))) bound12_25_0) bound12_25_1)
private theorem row12_26 : upto (fun j => part 12 L12 26 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 26 j = true))) bound12_26_0) bound12_26_1)
private theorem row12_27 : upto (fun j => part 12 L12 27 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 27 j = true))) bound12_27_0) bound12_27_1)
private theorem row12_28 : upto (fun j => part 12 L12 28 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 28 j = true))) bound12_28_0) bound12_28_1)
private theorem row12_29 : upto (fun j => part 12 L12 29 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 29 j = true))) bound12_29_0) bound12_29_1)
private theorem row12_30 : upto (fun j => part 12 L12 30 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 30 j = true))) bound12_30_0) bound12_30_1)
private theorem row12_31 : upto (fun j => part 12 L12 31 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 31 j = true))) bound12_31_0) bound12_31_1)
private theorem row12_32 : upto (fun j => part 12 L12 32 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 32 j = true))) bound12_32_0) bound12_32_1)
private theorem row12_33 : upto (fun j => part 12 L12 33 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 33 j = true))) bound12_33_0) bound12_33_1)
private theorem row12_34 : upto (fun j => part 12 L12 34 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 34 j = true))) bound12_34_0) bound12_34_1)
private theorem row12_35 : upto (fun j => part 12 L12 35 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 35 j = true))) bound12_35_0) bound12_35_1)
private theorem row12_36 : upto (fun j => part 12 L12 36 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 12 L12 36 j = true))) bound12_36_0) bound12_36_1)
private theorem row12_37 : upto (fun j => part 12 L12 37 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 37 j = true))) bound12_37_0)
private theorem row12_38 : upto (fun j => part 12 L12 38 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 38 j = true))) bound12_38_0)
private theorem row12_39 : upto (fun j => part 12 L12 39 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 39 j = true))) bound12_39_0)
private theorem row12_40 : upto (fun j => part 12 L12 40 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 40 j = true))) bound12_40_0)
private theorem row12_41 : upto (fun j => part 12 L12 41 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 41 j = true))) bound12_41_0)
private theorem row12_42 : upto (fun j => part 12 L12 42 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 42 j = true))) bound12_42_0)
private theorem row12_43 : upto (fun j => part 12 L12 43 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 43 j = true))) bound12_43_0)
private theorem row12_44 : upto (fun j => part 12 L12 44 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 44 j = true))) bound12_44_0)
private theorem row12_45 : upto (fun j => part 12 L12 45 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 45 j = true))) bound12_45_0)
private theorem row12_46 : upto (fun j => part 12 L12 46 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 46 j = true))) bound12_46_0)
private theorem row12_47 : upto (fun j => part 12 L12 47 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 47 j = true))) bound12_47_0)
private theorem row12_48 : upto (fun j => part 12 L12 48 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 48 j = true))) bound12_48_0)
private theorem row12_49 : upto (fun j => part 12 L12 49 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 49 j = true))) bound12_49_0)
private theorem row12_50 : upto (fun j => part 12 L12 50 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 50 j = true))) bound12_50_0)
private theorem row12_51 : upto (fun j => part 12 L12 51 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 51 j = true))) bound12_51_0)
private theorem row12_52 : upto (fun j => part 12 L12 52 j = true) 1 :=
  (grow (empty (f := (fun j => part 12 L12 52 j = true))) bound12_52_0)
theorem census12 : covers 12 L12 := by
  apply cover (m:=55) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 12 L12 i j = true) ((55-3-i)/16+1)))) row12_0) row12_1) row12_2) row12_3) row12_4) row12_5) row12_6) row12_7) row12_8) row12_9) row12_10) row12_11) row12_12) row12_13) row12_14) row12_15) row12_16) row12_17) row12_18) row12_19) row12_20) row12_21) row12_22) row12_23) row12_24) row12_25) row12_26) row12_27) row12_28) row12_29) row12_30) row12_31) row12_32) row12_33) row12_34) row12_35) row12_36) row12_37) row12_38) row12_39) row12_40) row12_41) row12_42) row12_43) row12_44) row12_45) row12_46) row12_47) row12_48) row12_49) row12_50) row12_51) row12_52)
end Packed
