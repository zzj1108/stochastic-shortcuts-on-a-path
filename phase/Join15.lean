import Coverage
import Case15_00
import Case15_01
import Case15_02
import Case15_03
import Case15_04
import Case15_05
import Case15_06
import Case15_07
import Case15_08
import Case15_09
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row15_0 : upto (fun j => part 15 L15 0 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 0 j = true))) bound15_0_0) bound15_0_1) bound15_0_2) bound15_0_3) bound15_0_4) bound15_0_5)
private theorem row15_1 : upto (fun j => part 15 L15 1 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 1 j = true))) bound15_1_0) bound15_1_1) bound15_1_2) bound15_1_3) bound15_1_4) bound15_1_5)
private theorem row15_2 : upto (fun j => part 15 L15 2 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 2 j = true))) bound15_2_0) bound15_2_1) bound15_2_2) bound15_2_3) bound15_2_4) bound15_2_5)
private theorem row15_3 : upto (fun j => part 15 L15 3 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 3 j = true))) bound15_3_0) bound15_3_1) bound15_3_2) bound15_3_3) bound15_3_4) bound15_3_5)
private theorem row15_4 : upto (fun j => part 15 L15 4 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 4 j = true))) bound15_4_0) bound15_4_1) bound15_4_2) bound15_4_3) bound15_4_4) bound15_4_5)
private theorem row15_5 : upto (fun j => part 15 L15 5 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 5 j = true))) bound15_5_0) bound15_5_1) bound15_5_2) bound15_5_3) bound15_5_4) bound15_5_5)
private theorem row15_6 : upto (fun j => part 15 L15 6 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 6 j = true))) bound15_6_0) bound15_6_1) bound15_6_2) bound15_6_3) bound15_6_4) bound15_6_5)
private theorem row15_7 : upto (fun j => part 15 L15 7 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 7 j = true))) bound15_7_0) bound15_7_1) bound15_7_2) bound15_7_3) bound15_7_4) bound15_7_5)
private theorem row15_8 : upto (fun j => part 15 L15 8 j = true) 6 :=
  (grow (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 8 j = true))) bound15_8_0) bound15_8_1) bound15_8_2) bound15_8_3) bound15_8_4) bound15_8_5)
private theorem row15_9 : upto (fun j => part 15 L15 9 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 9 j = true))) bound15_9_0) bound15_9_1) bound15_9_2) bound15_9_3) bound15_9_4)
private theorem row15_10 : upto (fun j => part 15 L15 10 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 10 j = true))) bound15_10_0) bound15_10_1) bound15_10_2) bound15_10_3) bound15_10_4)
private theorem row15_11 : upto (fun j => part 15 L15 11 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 11 j = true))) bound15_11_0) bound15_11_1) bound15_11_2) bound15_11_3) bound15_11_4)
private theorem row15_12 : upto (fun j => part 15 L15 12 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 12 j = true))) bound15_12_0) bound15_12_1) bound15_12_2) bound15_12_3) bound15_12_4)
private theorem row15_13 : upto (fun j => part 15 L15 13 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 13 j = true))) bound15_13_0) bound15_13_1) bound15_13_2) bound15_13_3) bound15_13_4)
private theorem row15_14 : upto (fun j => part 15 L15 14 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 14 j = true))) bound15_14_0) bound15_14_1) bound15_14_2) bound15_14_3) bound15_14_4)
private theorem row15_15 : upto (fun j => part 15 L15 15 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 15 j = true))) bound15_15_0) bound15_15_1) bound15_15_2) bound15_15_3) bound15_15_4)
private theorem row15_16 : upto (fun j => part 15 L15 16 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 16 j = true))) bound15_16_0) bound15_16_1) bound15_16_2) bound15_16_3) bound15_16_4)
private theorem row15_17 : upto (fun j => part 15 L15 17 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 17 j = true))) bound15_17_0) bound15_17_1) bound15_17_2) bound15_17_3) bound15_17_4)
private theorem row15_18 : upto (fun j => part 15 L15 18 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 18 j = true))) bound15_18_0) bound15_18_1) bound15_18_2) bound15_18_3) bound15_18_4)
private theorem row15_19 : upto (fun j => part 15 L15 19 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 19 j = true))) bound15_19_0) bound15_19_1) bound15_19_2) bound15_19_3) bound15_19_4)
private theorem row15_20 : upto (fun j => part 15 L15 20 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 20 j = true))) bound15_20_0) bound15_20_1) bound15_20_2) bound15_20_3) bound15_20_4)
private theorem row15_21 : upto (fun j => part 15 L15 21 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 21 j = true))) bound15_21_0) bound15_21_1) bound15_21_2) bound15_21_3) bound15_21_4)
private theorem row15_22 : upto (fun j => part 15 L15 22 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 22 j = true))) bound15_22_0) bound15_22_1) bound15_22_2) bound15_22_3) bound15_22_4)
private theorem row15_23 : upto (fun j => part 15 L15 23 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 23 j = true))) bound15_23_0) bound15_23_1) bound15_23_2) bound15_23_3) bound15_23_4)
private theorem row15_24 : upto (fun j => part 15 L15 24 j = true) 5 :=
  (grow (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 24 j = true))) bound15_24_0) bound15_24_1) bound15_24_2) bound15_24_3) bound15_24_4)
private theorem row15_25 : upto (fun j => part 15 L15 25 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 25 j = true))) bound15_25_0) bound15_25_1) bound15_25_2) bound15_25_3)
private theorem row15_26 : upto (fun j => part 15 L15 26 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 26 j = true))) bound15_26_0) bound15_26_1) bound15_26_2) bound15_26_3)
private theorem row15_27 : upto (fun j => part 15 L15 27 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 27 j = true))) bound15_27_0) bound15_27_1) bound15_27_2) bound15_27_3)
private theorem row15_28 : upto (fun j => part 15 L15 28 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 28 j = true))) bound15_28_0) bound15_28_1) bound15_28_2) bound15_28_3)
private theorem row15_29 : upto (fun j => part 15 L15 29 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 29 j = true))) bound15_29_0) bound15_29_1) bound15_29_2) bound15_29_3)
private theorem row15_30 : upto (fun j => part 15 L15 30 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 30 j = true))) bound15_30_0) bound15_30_1) bound15_30_2) bound15_30_3)
private theorem row15_31 : upto (fun j => part 15 L15 31 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 31 j = true))) bound15_31_0) bound15_31_1) bound15_31_2) bound15_31_3)
private theorem row15_32 : upto (fun j => part 15 L15 32 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 32 j = true))) bound15_32_0) bound15_32_1) bound15_32_2) bound15_32_3)
private theorem row15_33 : upto (fun j => part 15 L15 33 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 33 j = true))) bound15_33_0) bound15_33_1) bound15_33_2) bound15_33_3)
private theorem row15_34 : upto (fun j => part 15 L15 34 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 34 j = true))) bound15_34_0) bound15_34_1) bound15_34_2) bound15_34_3)
private theorem row15_35 : upto (fun j => part 15 L15 35 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 35 j = true))) bound15_35_0) bound15_35_1) bound15_35_2) bound15_35_3)
private theorem row15_36 : upto (fun j => part 15 L15 36 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 36 j = true))) bound15_36_0) bound15_36_1) bound15_36_2) bound15_36_3)
private theorem row15_37 : upto (fun j => part 15 L15 37 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 37 j = true))) bound15_37_0) bound15_37_1) bound15_37_2) bound15_37_3)
private theorem row15_38 : upto (fun j => part 15 L15 38 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 38 j = true))) bound15_38_0) bound15_38_1) bound15_38_2) bound15_38_3)
private theorem row15_39 : upto (fun j => part 15 L15 39 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 39 j = true))) bound15_39_0) bound15_39_1) bound15_39_2) bound15_39_3)
private theorem row15_40 : upto (fun j => part 15 L15 40 j = true) 4 :=
  (grow (grow (grow (grow (empty (f := (fun j => part 15 L15 40 j = true))) bound15_40_0) bound15_40_1) bound15_40_2) bound15_40_3)
private theorem row15_41 : upto (fun j => part 15 L15 41 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 41 j = true))) bound15_41_0) bound15_41_1) bound15_41_2)
private theorem row15_42 : upto (fun j => part 15 L15 42 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 42 j = true))) bound15_42_0) bound15_42_1) bound15_42_2)
private theorem row15_43 : upto (fun j => part 15 L15 43 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 43 j = true))) bound15_43_0) bound15_43_1) bound15_43_2)
private theorem row15_44 : upto (fun j => part 15 L15 44 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 44 j = true))) bound15_44_0) bound15_44_1) bound15_44_2)
private theorem row15_45 : upto (fun j => part 15 L15 45 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 45 j = true))) bound15_45_0) bound15_45_1) bound15_45_2)
private theorem row15_46 : upto (fun j => part 15 L15 46 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 46 j = true))) bound15_46_0) bound15_46_1) bound15_46_2)
private theorem row15_47 : upto (fun j => part 15 L15 47 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 47 j = true))) bound15_47_0) bound15_47_1) bound15_47_2)
private theorem row15_48 : upto (fun j => part 15 L15 48 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 48 j = true))) bound15_48_0) bound15_48_1) bound15_48_2)
private theorem row15_49 : upto (fun j => part 15 L15 49 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 49 j = true))) bound15_49_0) bound15_49_1) bound15_49_2)
private theorem row15_50 : upto (fun j => part 15 L15 50 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 50 j = true))) bound15_50_0) bound15_50_1) bound15_50_2)
private theorem row15_51 : upto (fun j => part 15 L15 51 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 51 j = true))) bound15_51_0) bound15_51_1) bound15_51_2)
private theorem row15_52 : upto (fun j => part 15 L15 52 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 52 j = true))) bound15_52_0) bound15_52_1) bound15_52_2)
private theorem row15_53 : upto (fun j => part 15 L15 53 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 53 j = true))) bound15_53_0) bound15_53_1) bound15_53_2)
private theorem row15_54 : upto (fun j => part 15 L15 54 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 54 j = true))) bound15_54_0) bound15_54_1) bound15_54_2)
private theorem row15_55 : upto (fun j => part 15 L15 55 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 55 j = true))) bound15_55_0) bound15_55_1) bound15_55_2)
private theorem row15_56 : upto (fun j => part 15 L15 56 j = true) 3 :=
  (grow (grow (grow (empty (f := (fun j => part 15 L15 56 j = true))) bound15_56_0) bound15_56_1) bound15_56_2)
private theorem row15_57 : upto (fun j => part 15 L15 57 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 57 j = true))) bound15_57_0) bound15_57_1)
private theorem row15_58 : upto (fun j => part 15 L15 58 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 58 j = true))) bound15_58_0) bound15_58_1)
private theorem row15_59 : upto (fun j => part 15 L15 59 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 59 j = true))) bound15_59_0) bound15_59_1)
private theorem row15_60 : upto (fun j => part 15 L15 60 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 60 j = true))) bound15_60_0) bound15_60_1)
private theorem row15_61 : upto (fun j => part 15 L15 61 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 61 j = true))) bound15_61_0) bound15_61_1)
private theorem row15_62 : upto (fun j => part 15 L15 62 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 62 j = true))) bound15_62_0) bound15_62_1)
private theorem row15_63 : upto (fun j => part 15 L15 63 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 63 j = true))) bound15_63_0) bound15_63_1)
private theorem row15_64 : upto (fun j => part 15 L15 64 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 64 j = true))) bound15_64_0) bound15_64_1)
private theorem row15_65 : upto (fun j => part 15 L15 65 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 65 j = true))) bound15_65_0) bound15_65_1)
private theorem row15_66 : upto (fun j => part 15 L15 66 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 66 j = true))) bound15_66_0) bound15_66_1)
private theorem row15_67 : upto (fun j => part 15 L15 67 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 67 j = true))) bound15_67_0) bound15_67_1)
private theorem row15_68 : upto (fun j => part 15 L15 68 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 68 j = true))) bound15_68_0) bound15_68_1)
private theorem row15_69 : upto (fun j => part 15 L15 69 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 69 j = true))) bound15_69_0) bound15_69_1)
private theorem row15_70 : upto (fun j => part 15 L15 70 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 70 j = true))) bound15_70_0) bound15_70_1)
private theorem row15_71 : upto (fun j => part 15 L15 71 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 71 j = true))) bound15_71_0) bound15_71_1)
private theorem row15_72 : upto (fun j => part 15 L15 72 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 15 L15 72 j = true))) bound15_72_0) bound15_72_1)
private theorem row15_73 : upto (fun j => part 15 L15 73 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 73 j = true))) bound15_73_0)
private theorem row15_74 : upto (fun j => part 15 L15 74 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 74 j = true))) bound15_74_0)
private theorem row15_75 : upto (fun j => part 15 L15 75 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 75 j = true))) bound15_75_0)
private theorem row15_76 : upto (fun j => part 15 L15 76 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 76 j = true))) bound15_76_0)
private theorem row15_77 : upto (fun j => part 15 L15 77 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 77 j = true))) bound15_77_0)
private theorem row15_78 : upto (fun j => part 15 L15 78 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 78 j = true))) bound15_78_0)
private theorem row15_79 : upto (fun j => part 15 L15 79 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 79 j = true))) bound15_79_0)
private theorem row15_80 : upto (fun j => part 15 L15 80 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 80 j = true))) bound15_80_0)
private theorem row15_81 : upto (fun j => part 15 L15 81 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 81 j = true))) bound15_81_0)
private theorem row15_82 : upto (fun j => part 15 L15 82 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 82 j = true))) bound15_82_0)
private theorem row15_83 : upto (fun j => part 15 L15 83 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 83 j = true))) bound15_83_0)
private theorem row15_84 : upto (fun j => part 15 L15 84 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 84 j = true))) bound15_84_0)
private theorem row15_85 : upto (fun j => part 15 L15 85 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 85 j = true))) bound15_85_0)
private theorem row15_86 : upto (fun j => part 15 L15 86 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 86 j = true))) bound15_86_0)
private theorem row15_87 : upto (fun j => part 15 L15 87 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 87 j = true))) bound15_87_0)
private theorem row15_88 : upto (fun j => part 15 L15 88 j = true) 1 :=
  (grow (empty (f := (fun j => part 15 L15 88 j = true))) bound15_88_0)
theorem census15 : covers 15 L15 := by
  apply cover (m:=91) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 15 L15 i j = true) ((91-3-i)/16+1)))) row15_0) row15_1) row15_2) row15_3) row15_4) row15_5) row15_6) row15_7) row15_8) row15_9) row15_10) row15_11) row15_12) row15_13) row15_14) row15_15) row15_16) row15_17) row15_18) row15_19) row15_20) row15_21) row15_22) row15_23) row15_24) row15_25) row15_26) row15_27) row15_28) row15_29) row15_30) row15_31) row15_32) row15_33) row15_34) row15_35) row15_36) row15_37) row15_38) row15_39) row15_40) row15_41) row15_42) row15_43) row15_44) row15_45) row15_46) row15_47) row15_48) row15_49) row15_50) row15_51) row15_52) row15_53) row15_54) row15_55) row15_56) row15_57) row15_58) row15_59) row15_60) row15_61) row15_62) row15_63) row15_64) row15_65) row15_66) row15_67) row15_68) row15_69) row15_70) row15_71) row15_72) row15_73) row15_74) row15_75) row15_76) row15_77) row15_78) row15_79) row15_80) row15_81) row15_82) row15_83) row15_84) row15_85) row15_86) row15_87) row15_88)
end Packed
