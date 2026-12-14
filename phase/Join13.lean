import Coverage
import Case13_00
import Case13_01
import Case13_02
import Case13_03
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row13_0 : upto (fun j => part 13 L13 0 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 0 j = true))) bound13_0_0) bound13_0_1) bound13_0_2) bound13_0_3)
private theorem row13_1 : upto (fun j => part 13 L13 1 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 1 j = true))) bound13_1_0) bound13_1_1) bound13_1_2) bound13_1_3)
private theorem row13_2 : upto (fun j => part 13 L13 2 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 2 j = true))) bound13_2_0) bound13_2_1) bound13_2_2) bound13_2_3)
private theorem row13_3 : upto (fun j => part 13 L13 3 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 3 j = true))) bound13_3_0) bound13_3_1) bound13_3_2) bound13_3_3)
private theorem row13_4 : upto (fun j => part 13 L13 4 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 4 j = true))) bound13_4_0) bound13_4_1) bound13_4_2) bound13_4_3)
private theorem row13_5 : upto (fun j => part 13 L13 5 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 5 j = true))) bound13_5_0) bound13_5_1) bound13_5_2) bound13_5_3)
private theorem row13_6 : upto (fun j => part 13 L13 6 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 6 j = true))) bound13_6_0) bound13_6_1) bound13_6_2) bound13_6_3)
private theorem row13_7 : upto (fun j => part 13 L13 7 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 7 j = true))) bound13_7_0) bound13_7_1) bound13_7_2) bound13_7_3)
private theorem row13_8 : upto (fun j => part 13 L13 8 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 8 j = true))) bound13_8_0) bound13_8_1) bound13_8_2) bound13_8_3)
private theorem row13_9 : upto (fun j => part 13 L13 9 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 9 j = true))) bound13_9_0) bound13_9_1) bound13_9_2) bound13_9_3)
private theorem row13_10 : upto (fun j => part 13 L13 10 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 10 j = true))) bound13_10_0) bound13_10_1) bound13_10_2) bound13_10_3)
private theorem row13_11 : upto (fun j => part 13 L13 11 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 11 j = true))) bound13_11_0) bound13_11_1) bound13_11_2) bound13_11_3)
private theorem row13_12 : upto (fun j => part 13 L13 12 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 12 j = true))) bound13_12_0) bound13_12_1) bound13_12_2) bound13_12_3)
private theorem row13_13 : upto (fun j => part 13 L13 13 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 13 j = true))) bound13_13_0) bound13_13_1) bound13_13_2) bound13_13_3)
private theorem row13_14 : upto (fun j => part 13 L13 14 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 14 j = true))) bound13_14_0) bound13_14_1) bound13_14_2) bound13_14_3)
private theorem row13_15 : upto (fun j => part 13 L13 15 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 13 L13 15 j = true))) bound13_15_0) bound13_15_1) bound13_15_2) bound13_15_3)
private theorem row13_16 : upto (fun j => part 13 L13 16 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 16 j = true))) bound13_16_0) bound13_16_1) bound13_16_2)
private theorem row13_17 : upto (fun j => part 13 L13 17 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 17 j = true))) bound13_17_0) bound13_17_1) bound13_17_2)
private theorem row13_18 : upto (fun j => part 13 L13 18 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 18 j = true))) bound13_18_0) bound13_18_1) bound13_18_2)
private theorem row13_19 : upto (fun j => part 13 L13 19 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 19 j = true))) bound13_19_0) bound13_19_1) bound13_19_2)
private theorem row13_20 : upto (fun j => part 13 L13 20 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 20 j = true))) bound13_20_0) bound13_20_1) bound13_20_2)
private theorem row13_21 : upto (fun j => part 13 L13 21 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 21 j = true))) bound13_21_0) bound13_21_1) bound13_21_2)
private theorem row13_22 : upto (fun j => part 13 L13 22 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 22 j = true))) bound13_22_0) bound13_22_1) bound13_22_2)
private theorem row13_23 : upto (fun j => part 13 L13 23 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 23 j = true))) bound13_23_0) bound13_23_1) bound13_23_2)
private theorem row13_24 : upto (fun j => part 13 L13 24 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 24 j = true))) bound13_24_0) bound13_24_1) bound13_24_2)
private theorem row13_25 : upto (fun j => part 13 L13 25 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 25 j = true))) bound13_25_0) bound13_25_1) bound13_25_2)
private theorem row13_26 : upto (fun j => part 13 L13 26 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 26 j = true))) bound13_26_0) bound13_26_1) bound13_26_2)
private theorem row13_27 : upto (fun j => part 13 L13 27 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 27 j = true))) bound13_27_0) bound13_27_1) bound13_27_2)
private theorem row13_28 : upto (fun j => part 13 L13 28 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 28 j = true))) bound13_28_0) bound13_28_1) bound13_28_2)
private theorem row13_29 : upto (fun j => part 13 L13 29 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 29 j = true))) bound13_29_0) bound13_29_1) bound13_29_2)
private theorem row13_30 : upto (fun j => part 13 L13 30 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 30 j = true))) bound13_30_0) bound13_30_1) bound13_30_2)
private theorem row13_31 : upto (fun j => part 13 L13 31 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 13 L13 31 j = true))) bound13_31_0) bound13_31_1) bound13_31_2)
private theorem row13_32 : upto (fun j => part 13 L13 32 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 32 j = true))) bound13_32_0) bound13_32_1)
private theorem row13_33 : upto (fun j => part 13 L13 33 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 33 j = true))) bound13_33_0) bound13_33_1)
private theorem row13_34 : upto (fun j => part 13 L13 34 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 34 j = true))) bound13_34_0) bound13_34_1)
private theorem row13_35 : upto (fun j => part 13 L13 35 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 35 j = true))) bound13_35_0) bound13_35_1)
private theorem row13_36 : upto (fun j => part 13 L13 36 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 36 j = true))) bound13_36_0) bound13_36_1)
private theorem row13_37 : upto (fun j => part 13 L13 37 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 37 j = true))) bound13_37_0) bound13_37_1)
private theorem row13_38 : upto (fun j => part 13 L13 38 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 38 j = true))) bound13_38_0) bound13_38_1)
private theorem row13_39 : upto (fun j => part 13 L13 39 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 39 j = true))) bound13_39_0) bound13_39_1)
private theorem row13_40 : upto (fun j => part 13 L13 40 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 40 j = true))) bound13_40_0) bound13_40_1)
private theorem row13_41 : upto (fun j => part 13 L13 41 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 41 j = true))) bound13_41_0) bound13_41_1)
private theorem row13_42 : upto (fun j => part 13 L13 42 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 42 j = true))) bound13_42_0) bound13_42_1)
private theorem row13_43 : upto (fun j => part 13 L13 43 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 43 j = true))) bound13_43_0) bound13_43_1)
private theorem row13_44 : upto (fun j => part 13 L13 44 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 44 j = true))) bound13_44_0) bound13_44_1)
private theorem row13_45 : upto (fun j => part 13 L13 45 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 45 j = true))) bound13_45_0) bound13_45_1)
private theorem row13_46 : upto (fun j => part 13 L13 46 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 46 j = true))) bound13_46_0) bound13_46_1)
private theorem row13_47 : upto (fun j => part 13 L13 47 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 13 L13 47 j = true))) bound13_47_0) bound13_47_1)
private theorem row13_48 : upto (fun j => part 13 L13 48 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 48 j = true))) bound13_48_0)
private theorem row13_49 : upto (fun j => part 13 L13 49 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 49 j = true))) bound13_49_0)
private theorem row13_50 : upto (fun j => part 13 L13 50 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 50 j = true))) bound13_50_0)
private theorem row13_51 : upto (fun j => part 13 L13 51 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 51 j = true))) bound13_51_0)
private theorem row13_52 : upto (fun j => part 13 L13 52 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 52 j = true))) bound13_52_0)
private theorem row13_53 : upto (fun j => part 13 L13 53 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 53 j = true))) bound13_53_0)
private theorem row13_54 : upto (fun j => part 13 L13 54 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 54 j = true))) bound13_54_0)
private theorem row13_55 : upto (fun j => part 13 L13 55 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 55 j = true))) bound13_55_0)
private theorem row13_56 : upto (fun j => part 13 L13 56 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 56 j = true))) bound13_56_0)
private theorem row13_57 : upto (fun j => part 13 L13 57 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 57 j = true))) bound13_57_0)
private theorem row13_58 : upto (fun j => part 13 L13 58 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 58 j = true))) bound13_58_0)
private theorem row13_59 : upto (fun j => part 13 L13 59 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 59 j = true))) bound13_59_0)
private theorem row13_60 : upto (fun j => part 13 L13 60 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 60 j = true))) bound13_60_0)
private theorem row13_61 : upto (fun j => part 13 L13 61 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 61 j = true))) bound13_61_0)
private theorem row13_62 : upto (fun j => part 13 L13 62 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 62 j = true))) bound13_62_0)
private theorem row13_63 : upto (fun j => part 13 L13 63 j = true) 1 :=
  (grow (empty (f := (fun j => part 13 L13 63 j = true))) bound13_63_0)
theorem census13 : covers 13 L13 := by
  apply cover (m:=66) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 13 L13 i j = true) ((66-3-i)/16+1)))) row13_0) row13_1) row13_2) row13_3) row13_4) row13_5) row13_6) row13_7) row13_8) row13_9) row13_10) row13_11) row13_12) row13_13) row13_14) row13_15) row13_16) row13_17) row13_18) row13_19) row13_20) row13_21) row13_22) row13_23) row13_24) row13_25) row13_26) row13_27) row13_28) row13_29) row13_30) row13_31) row13_32) row13_33) row13_34) row13_35) row13_36) row13_37) row13_38) row13_39) row13_40) row13_41) row13_42) row13_43) row13_44) row13_45) row13_46) row13_47) row13_48) row13_49) row13_50) row13_51) row13_52) row13_53) row13_54) row13_55) row13_56) row13_57) row13_58) row13_59) row13_60) row13_61) row13_62) row13_63)
end Packed
