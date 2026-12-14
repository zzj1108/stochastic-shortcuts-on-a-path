import TreeProof
import Tests
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Packed.Fast
private theorem r0 : rest 0 0 :=
  (addBand b0_0 (addBand b0_4 (addBand b0_8 (addBand b0_12 (addBand b0_15 (addBand b0_17 (addBand b0_21 (addBand b0_26 (addBand b0_35 (by unfold rest;decide +kernel : rest 0 55))))))))))
private theorem r1 : rest 1 0 :=
  (addBand b1_0 (addBand b1_3 (addBand b1_4 (addBand b1_5 (addBand b1_6 (addBand b1_7 (addBand b1_8 (addBand b1_11 (addBand b1_13 (addBand b1_14 (addBand b1_15 (addBand b1_16 (addBand b1_17 (addBand b1_20 (addBand b1_21 (addBand b1_22 (addBand b1_23 (addBand b1_24 (addBand b1_27 (addBand b1_36 (by unfold rest;decide +kernel : rest 1 54)))))))))))))))))))))
private theorem b2_2 : band 2 2 1=true :=
  singleBand (k:=4) (by decide +kernel) (addPart p2_4_0 (addPart p2_4_33 (by unfold more;decide +kernel : more 2 4 51)))
private theorem b2_3 : band 2 3 1=true :=
  singleBand (k:=5) (by decide +kernel) (addPart p2_5_0 (addPart p2_5_20 (addPart p2_5_37 (by unfold more;decide +kernel : more 2 5 50))))
private theorem b2_4 : band 2 4 1=true :=
  singleBand (k:=6) (by decide +kernel) (addPart p2_6_0 (addPart p2_6_20 (addPart p2_6_37 (by unfold more;decide +kernel : more 2 6 49))))
private theorem b2_5 : band 2 5 1=true :=
  singleBand (k:=7) (by decide +kernel) (addPart p2_7_0 (addPart p2_7_19 (addPart p2_7_32 (by unfold more;decide +kernel : more 2 7 48))))
private theorem b2_6 : band 2 6 1=true :=
  singleBand (k:=8) (by decide +kernel) (addPart p2_8_0 (addPart p2_8_16 (addPart p2_8_30 (by unfold more;decide +kernel : more 2 8 46))))
private theorem b2_7 : band 2 7 1=true :=
  singleBand (k:=9) (by decide +kernel) (addPart p2_9_0 (addPart p2_9_22 (by unfold more;decide +kernel : more 2 9 44)))
private theorem b2_12 : band 2 12 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p2_15_0 (addPart p2_15_20 (by unfold more;decide +kernel : more 2 15 41)))
private theorem b2_13 : band 2 13 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p2_16_0 (addPart p2_16_18 (by unfold more;decide +kernel : more 2 16 40)))
private theorem b2_14 : band 2 14 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p2_17_0 (addPart p2_17_21 (by unfold more;decide +kernel : more 2 17 38)))
private theorem b2_15 : band 2 15 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p2_18_0 (addPart p2_18_20 (by unfold more;decide +kernel : more 2 18 36)))
private theorem b2_20 : band 2 20 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p2_25_0 (addPart p2_25_11 (by unfold more;decide +kernel : more 2 25 33)))
private theorem b2_21 : band 2 21 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p2_26_0 (addPart p2_26_10 (addPart p2_26_27 (by unfold more;decide +kernel : more 2 26 31))))
private theorem b2_22 : band 2 22 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p2_27_0 (addPart p2_27_13 (by unfold more;decide +kernel : more 2 27 29)))
private theorem b2_23 : band 2 23 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p2_28_0 (addPart p2_28_14 (by unfold more;decide +kernel : more 2 28 26)))
private theorem r2 : rest 2 0 :=
  (addBand b2_0 (addBand b2_2 (addBand b2_3 (addBand b2_4 (addBand b2_5 (addBand b2_6 (addBand b2_7 (addBand b2_8 (addBand b2_11 (addBand b2_12 (addBand b2_13 (addBand b2_14 (addBand b2_15 (addBand b2_16 (addBand b2_18 (addBand b2_19 (addBand b2_20 (addBand b2_21 (addBand b2_22 (addBand b2_23 (addBand b2_24 (addBand b2_26 (addBand b2_28 (addBand b2_29 (addBand b2_30 (addBand b2_36 (by unfold rest;decide +kernel : rest 2 53)))))))))))))))))))))))))))
private theorem b3_1 : band 3 1 1=true :=
  singleBand (k:=4) (by decide +kernel) (addPart p3_4_0 (addPart p3_4_35 (by unfold more;decide +kernel : more 3 4 51)))
private theorem b3_2 : band 3 2 1=true :=
  singleBand (k:=5) (by decide +kernel) (addPart p3_5_0 (addPart p3_5_13 (addPart p3_5_28 (addPart p3_5_45 (by unfold more;decide +kernel : more 3 5 50)))))
private theorem b3_3 : band 3 3 1=true :=
  singleBand (k:=6) (by decide +kernel) (addPart p3_6_0 (addPart p3_6_10 (addPart p3_6_20 (addPart p3_6_27 (addPart p3_6_37 (by unfold more;decide +kernel : more 3 6 49))))))
private theorem b3_4 : band 3 4 1=true :=
  singleBand (k:=7) (by decide +kernel) (addPart p3_7_0 (addPart p3_7_10 (addPart p3_7_19 (addPart p3_7_26 (addPart p3_7_35 (by unfold more;decide +kernel : more 3 7 47))))))
private theorem b3_5 : band 3 5 1=true :=
  singleBand (k:=8) (by decide +kernel) (addPart p3_8_0 (addPart p3_8_9 (addPart p3_8_20 (addPart p3_8_25 (addPart p3_8_34 (addPart p3_8_41 (by unfold more;decide +kernel : more 3 8 45)))))))
private theorem b3_6 : band 3 6 1=true :=
  singleBand (k:=9) (by decide +kernel) (addPart p3_9_0 (addPart p3_9_15 (addPart p3_9_26 (by unfold more;decide +kernel : more 3 9 42))))
private theorem b3_10 : band 3 10 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p3_14_0 (addPart p3_14_30 (by unfold more;decide +kernel : more 3 14 42)))
private theorem b3_11 : band 3 11 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p3_15_0 (addPart p3_15_17 (addPart p3_15_29 (by unfold more;decide +kernel : more 3 15 41))))
private theorem b3_12 : band 3 12 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p3_16_0 (addPart p3_16_10 (addPart p3_16_18 (addPart p3_16_29 (by unfold more;decide +kernel : more 3 16 39)))))
private theorem b3_13 : band 3 13 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p3_17_0 (addPart p3_17_10 (addPart p3_17_19 (addPart p3_17_27 (by unfold more;decide +kernel : more 3 17 37)))))
private theorem b3_14 : band 3 14 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p3_18_0 (addPart p3_18_12 (addPart p3_18_19 (addPart p3_18_26 (by unfold more;decide +kernel : more 3 18 34)))))
private theorem b3_15 : band 3 15 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p3_19_0 (addPart p3_19_14 (by unfold more;decide +kernel : more 3 19 31)))
private theorem b3_19 : band 3 19 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p3_25_0 (addPart p3_25_12 (by unfold more;decide +kernel : more 3 25 32)))
private theorem b3_20 : band 3 20 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p3_26_0 (addPart p3_26_9 (addPart p3_26_16 (by unfold more;decide +kernel : more 3 26 30))))
private theorem b3_21 : band 3 21 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p3_27_0 (addPart p3_27_10 (addPart p3_27_23 (by unfold more;decide +kernel : more 3 27 27))))
private theorem b3_22 : band 3 22 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p3_28_0 (addPart p3_28_11 (addPart p3_28_19 (by unfold more;decide +kernel : more 3 28 24))))
private theorem b3_23 : band 3 23 1=true :=
  singleBand (k:=29) (by decide +kernel) (addPart p3_29_0 (addPart p3_29_17 (by unfold more;decide +kernel : more 3 29 20)))
private theorem b3_26 : band 3 26 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p3_35_0 (addPart p3_35_14 (by unfold more;decide +kernel : more 3 35 24)))
private theorem b3_27 : band 3 27 1=true :=
  singleBand (k:=36) (by decide +kernel) (addPart p3_36_0 (addPart p3_36_3 (addPart p3_36_13 (by unfold more;decide +kernel : more 3 36 21))))
private theorem b3_28 : band 3 28 1=true :=
  singleBand (k:=37) (by decide +kernel) (addPart p3_37_0 (addPart p3_37_7 (by unfold more;decide +kernel : more 3 37 18)))
private theorem b3_29 : band 3 29 1=true :=
  singleBand (k:=38) (by decide +kernel) (addPart p3_38_0 (addPart p3_38_11 (by unfold more;decide +kernel : more 3 38 14)))
private theorem r3 : rest 3 0 :=
  (addBand b3_0 (addBand b3_1 (addBand b3_2 (addBand b3_3 (addBand b3_4 (addBand b3_5 (addBand b3_6 (addBand b3_7 (addBand b3_10 (addBand b3_11 (addBand b3_12 (addBand b3_13 (addBand b3_14 (addBand b3_15 (addBand b3_16 (addBand b3_18 (addBand b3_19 (addBand b3_20 (addBand b3_21 (addBand b3_22 (addBand b3_23 (addBand b3_24 (addBand b3_26 (addBand b3_27 (addBand b3_28 (addBand b3_29 (addBand b3_30 (addBand b3_34 (by unfold rest;decide +kernel : rest 3 52)))))))))))))))))))))))))))))
private theorem b4_1 : band 4 1 1=true :=
  singleBand (k:=5) (by decide +kernel) (addPart p4_5_0 (addPart p4_5_27 (by unfold more;decide +kernel : more 4 5 50)))
private theorem b4_2 : band 4 2 1=true :=
  singleBand (k:=6) (by decide +kernel) (addPart p4_6_0 (addPart p4_6_11 (addPart p4_6_25 (addPart p4_6_32 (addPart p4_6_40 (by unfold more;decide +kernel : more 4 6 48))))))
private theorem b4_3 : band 4 3 1=true :=
  singleBand (k:=7) (by decide +kernel) (addPart p4_7_0 (addPart p4_7_9 (addPart p4_7_17 (addPart p4_7_24 (addPart p4_7_30 (addPart p4_7_35 (by unfold more;decide +kernel : more 4 7 46)))))))
private theorem b4_4 : band 4 4 1=true :=
  singleBand (k:=8) (by decide +kernel) (addPart p4_8_0 (addPart p4_8_7 (addPart p4_8_13 (addPart p4_8_17 (addPart p4_8_22 (addPart p4_8_24 (addPart p4_8_29 (addPart p4_8_34 (addPart p4_8_42 (by unfold more;decide +kernel : more 4 8 43))))))))))
private theorem b4_5 : band 4 5 1=true :=
  singleBand (k:=9) (by decide +kernel) (addPart p4_9_0 (addPart p4_9_13 (addPart p4_9_21 (addPart p4_9_28 (by unfold more;decide +kernel : more 4 9 40)))))
private theorem b4_9 : band 4 9 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p4_14_0 (addPart p4_14_35 (by unfold more;decide +kernel : more 4 14 42)))
private theorem b4_10 : band 4 10 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p4_15_0 (addPart p4_15_19 (by unfold more;decide +kernel : more 4 15 40)))
private theorem b4_11 : band 4 11 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p4_16_0 (addPart p4_16_9 (addPart p4_16_18 (addPart p4_16_24 (addPart p4_16_35 (by unfold more;decide +kernel : more 4 16 38))))))
private theorem b4_12 : band 4 12 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p4_17_0 (addPart p4_17_7 (addPart p4_17_15 (addPart p4_17_20 (addPart p4_17_23 (addPart p4_17_28 (by unfold more;decide +kernel : more 4 17 35)))))))
private theorem b4_13 : band 4 13 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p4_18_0 (addPart p4_18_7 (addPart p4_18_13 (addPart p4_18_15 (addPart p4_18_19 (addPart p4_18_21 (addPart p4_18_22 (addPart p4_18_26 (addPart p4_18_30 (by unfold more;decide +kernel : more 4 18 32))))))))))
private theorem b4_14 : band 4 14 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p4_19_0 (addPart p4_19_12 (addPart p4_19_19 (addPart p4_19_27 (by unfold more;decide +kernel : more 4 19 28)))))
private theorem b4_17 : band 4 17 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p4_24_0 (addPart p4_24_22 (by unfold more;decide +kernel : more 4 24 33)))
private theorem b4_18 : band 4 18 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p4_25_0 (addPart p4_25_16 (by unfold more;decide +kernel : more 4 25 31)))
private theorem b4_19 : band 4 19 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p4_26_0 (addPart p4_26_14 (addPart p4_26_21 (by unfold more;decide +kernel : more 4 26 28))))
private theorem b4_20 : band 4 20 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p4_27_0 (addPart p4_27_12 (addPart p4_27_15 (addPart p4_27_23 (by unfold more;decide +kernel : more 4 27 25)))))
private theorem b4_21 : band 4 21 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p4_28_0 (addPart p4_28_11 (addPart p4_28_13 (addPart p4_28_14 (by unfold more;decide +kernel : more 4 28 21)))))
private theorem b4_22 : band 4 22 1=true :=
  singleBand (k:=29) (by decide +kernel) (addPart p4_29_0 (addPart p4_29_14 (by unfold more;decide +kernel : more 4 29 17)))
private theorem b4_25 : band 4 25 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p4_35_0 (addPart p4_35_21 (by unfold more;decide +kernel : more 4 35 22)))
private theorem b4_26 : band 4 26 1=true :=
  singleBand (k:=36) (by decide +kernel) (addPart p4_36_0 (addPart p4_36_9 (by unfold more;decide +kernel : more 4 36 19)))
private theorem b4_27 : band 4 27 1=true :=
  singleBand (k:=37) (by decide +kernel) (addPart p4_37_0 (addPart p4_37_8 (by unfold more;decide +kernel : more 4 37 15)))
private theorem b4_28 : band 4 28 1=true :=
  singleBand (k:=38) (by decide +kernel) (addPart p4_38_0 (addPart p4_38_8 (by unfold more;decide +kernel : more 4 38 11)))
private theorem r4 : rest 4 0 :=
  (addBand b4_0 (addBand b4_1 (addBand b4_2 (addBand b4_3 (addBand b4_4 (addBand b4_5 (addBand b4_6 (addBand b4_8 (addBand b4_9 (addBand b4_10 (addBand b4_11 (addBand b4_12 (addBand b4_13 (addBand b4_14 (addBand b4_15 (addBand b4_17 (addBand b4_18 (addBand b4_19 (addBand b4_20 (addBand b4_21 (addBand b4_22 (addBand b4_23 (addBand b4_25 (addBand b4_26 (addBand b4_27 (addBand b4_28 (addBand b4_29 (addBand b4_32 (addBand b4_33 (by unfold rest;decide +kernel : rest 4 51))))))))))))))))))))))))))))))
private theorem b5_1 : band 5 1 1=true :=
  singleBand (k:=6) (by decide +kernel) (addPart p5_6_0 (addPart p5_6_26 (by unfold more;decide +kernel : more 5 6 47)))
private theorem b5_2 : band 5 2 1=true :=
  singleBand (k:=7) (by decide +kernel) (addPart p5_7_0 (addPart p5_7_11 (addPart p5_7_19 (addPart p5_7_25 (addPart p5_7_31 (addPart p5_7_43 (by unfold more;decide +kernel : more 5 7 44)))))))
private theorem b5_3 : band 5 3 1=true :=
  singleBand (k:=8) (by decide +kernel) (addPart p5_8_0 (addPart p5_8_8 (addPart p5_8_15 (addPart p5_8_17 (addPart p5_8_18 (addPart p5_8_23 (addPart p5_8_24 (addPart p5_8_25 (addPart p5_8_30 (addPart p5_8_35 (by unfold more;decide +kernel : more 5 8 41)))))))))))
private theorem b5_4 : band 5 4 1=true :=
  singleBand (k:=9) (by decide +kernel) (addPart p5_9_0 (addPart p5_9_13 (addPart p5_9_19 (addPart p5_9_24 (addPart p5_9_32 (by unfold more;decide +kernel : more 5 9 37))))))
private theorem b5_7 : band 5 7 1=true :=
  singleBand (k:=13) (by decide +kernel) (addPart p5_13_0 (addPart p5_13_21 (by unfold more;decide +kernel : more 5 13 43)))
private theorem b5_8 : band 5 8 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p5_14_0 (addPart p5_14_25 (by unfold more;decide +kernel : more 5 14 41)))
private theorem b5_9 : band 5 9 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p5_15_0 (addPart p5_15_24 (by unfold more;decide +kernel : more 5 15 39)))
private theorem b5_10 : band 5 10 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p5_16_0 (addPart p5_16_17 (addPart p5_16_29 (by unfold more;decide +kernel : more 5 16 36))))
private theorem b5_11 : band 5 11 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p5_17_0 (addPart p5_17_8 (addPart p5_17_15 (addPart p5_17_20 (addPart p5_17_23 (addPart p5_17_30 (by unfold more;decide +kernel : more 5 17 33)))))))
private theorem b5_12 : band 5 12 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p5_18_0 (addPart p5_18_7 (addPart p5_18_11 (addPart p5_18_15 (addPart p5_18_16 (addPart p5_18_21 (addPart p5_18_22 (addPart p5_18_26 (by unfold more;decide +kernel : more 5 18 29)))))))))
private theorem b5_13 : band 5 13 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p5_19_0 (addPart p5_19_8 (addPart p5_19_15 (addPart p5_19_23 (by unfold more;decide +kernel : more 5 19 25)))))
private theorem b5_16 : band 5 16 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p5_24_0 (addPart p5_24_21 (by unfold more;decide +kernel : more 5 24 32)))
private theorem b5_17 : band 5 17 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p5_25_0 (addPart p5_25_9 (addPart p5_25_21 (addPart p5_25_26 (by unfold more;decide +kernel : more 5 25 29)))))
private theorem b5_18 : band 5 18 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p5_26_0 (addPart p5_26_10 (addPart p5_26_20 (by unfold more;decide +kernel : more 5 26 26))))
private theorem b5_19 : band 5 19 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p5_27_0 (addPart p5_27_9 (addPart p5_27_18 (by unfold more;decide +kernel : more 5 27 22))))
private theorem b5_20 : band 5 20 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p5_28_0 (addPart p5_28_7 (addPart p5_28_13 (by unfold more;decide +kernel : more 5 28 18))))
private theorem b5_24 : band 5 24 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p5_35_0 (addPart p5_35_13 (by unfold more;decide +kernel : more 5 35 20)))
private theorem b5_25 : band 5 25 1=true :=
  singleBand (k:=36) (by decide +kernel) (addPart p5_36_0 (addPart p5_36_13 (by unfold more;decide +kernel : more 5 36 16)))
private theorem r5 : rest 5 0 :=
  (addBand b5_0 (addBand b5_1 (addBand b5_2 (addBand b5_3 (addBand b5_4 (addBand b5_5 (addBand b5_6 (addBand b5_7 (addBand b5_8 (addBand b5_9 (addBand b5_10 (addBand b5_11 (addBand b5_12 (addBand b5_13 (addBand b5_14 (addBand b5_16 (addBand b5_17 (addBand b5_18 (addBand b5_19 (addBand b5_20 (addBand b5_21 (addBand b5_23 (addBand b5_24 (addBand b5_25 (addBand b5_26 (addBand b5_27 (addBand b5_30 (by unfold rest;decide +kernel : rest 5 50))))))))))))))))))))))))))))
private theorem b6_1 : band 6 1 1=true :=
  singleBand (k:=7) (by decide +kernel) (addPart p6_7_0 (addPart p6_7_23 (addPart p6_7_32 (by unfold more;decide +kernel : more 6 7 42))))
private theorem b6_2 : band 6 2 1=true :=
  singleBand (k:=8) (by decide +kernel) (addPart p6_8_0 (addPart p6_8_10 (addPart p6_8_17 (addPart p6_8_22 (addPart p6_8_24 (addPart p6_8_25 (addPart p6_8_30 (addPart p6_8_35 (by unfold more;decide +kernel : more 6 8 38)))))))))
private theorem b6_3 : band 6 3 1=true :=
  singleBand (k:=9) (by decide +kernel) (addPart p6_9_0 (addPart p6_9_14 (addPart p6_9_21 (addPart p6_9_24 (addPart p6_9_29 (by unfold more;decide +kernel : more 6 9 34))))))
private theorem b6_5 : band 6 5 1=true :=
  singleBand (k:=12) (by decide +kernel) (addPart p6_12_0 (addPart p6_12_37 (by unfold more;decide +kernel : more 6 12 44)))
private theorem b6_6 : band 6 6 1=true :=
  singleBand (k:=13) (by decide +kernel) (addPart p6_13_0 (addPart p6_13_14 (addPart p6_13_26 (by unfold more;decide +kernel : more 6 13 42))))
private theorem b6_7 : band 6 7 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p6_14_0 (addPart p6_14_12 (addPart p6_14_25 (addPart p6_14_35 (by unfold more;decide +kernel : more 6 14 40)))))
private theorem b6_8 : band 6 8 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p6_15_0 (addPart p6_15_18 (addPart p6_15_33 (by unfold more;decide +kernel : more 6 15 37))))
private theorem b6_9 : band 6 9 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p6_16_0 (addPart p6_16_17 (by unfold more;decide +kernel : more 6 16 34)))
private theorem b6_10 : band 6 10 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p6_17_0 (addPart p6_17_14 (addPart p6_17_21 (by unfold more;decide +kernel : more 6 17 30))))
private theorem b6_11 : band 6 11 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p6_18_0 (addPart p6_18_8 (addPart p6_18_14 (addPart p6_18_15 (addPart p6_18_16 (addPart p6_18_21 (addPart p6_18_24 (by unfold more;decide +kernel : more 6 18 26))))))))
private theorem b6_12 : band 6 12 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p6_19_0 (addPart p6_19_11 (addPart p6_19_17 (by unfold more;decide +kernel : more 6 19 21))))
private theorem b6_15 : band 6 15 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p6_24_0 (addPart p6_24_18 (by unfold more;decide +kernel : more 6 24 30)))
private theorem b6_16 : band 6 16 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p6_25_0 (addPart p6_25_11 (addPart p6_25_22 (by unfold more;decide +kernel : more 6 25 27))))
private theorem b6_17 : band 6 17 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p6_26_0 (addPart p6_26_3 (addPart p6_26_10 (addPart p6_26_20 (by unfold more;decide +kernel : more 6 26 23)))))
private theorem b6_18 : band 6 18 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p6_27_0 (addPart p6_27_8 (addPart p6_27_17 (by unfold more;decide +kernel : more 6 27 19))))
private theorem b6_19 : band 6 19 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p6_28_0 (addPart p6_28_7 (by unfold more;decide +kernel : more 6 28 14)))
private theorem b6_23 : band 6 23 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p6_35_0 (addPart p6_35_14 (by unfold more;decide +kernel : more 6 35 17)))
private theorem b6_24 : band 6 24 1=true :=
  singleBand (k:=36) (by decide +kernel) (addPart p6_36_0 (addPart p6_36_3 (by unfold more;decide +kernel : more 6 36 13)))
private theorem r6 : rest 6 0 :=
  (addBand b6_0 (addBand b6_1 (addBand b6_2 (addBand b6_3 (addBand b6_4 (addBand b6_5 (addBand b6_6 (addBand b6_7 (addBand b6_8 (addBand b6_9 (addBand b6_10 (addBand b6_11 (addBand b6_12 (addBand b6_13 (addBand b6_15 (addBand b6_16 (addBand b6_17 (addBand b6_18 (addBand b6_19 (addBand b6_20 (addBand b6_22 (addBand b6_23 (addBand b6_24 (addBand b6_25 (addBand b6_29 (by unfold rest;decide +kernel : rest 6 49))))))))))))))))))))))))))
private theorem b7_1 : band 7 1 1=true :=
  singleBand (k:=8) (by decide +kernel) (addPart p7_8_0 (addPart p7_8_22 (addPart p7_8_29 (by unfold more;decide +kernel : more 7 8 35))))
private theorem b7_2 : band 7 2 1=true :=
  singleBand (k:=9) (by decide +kernel) (addPart p7_9_0 (addPart p7_9_17 (addPart p7_9_29 (by unfold more;decide +kernel : more 7 9 30))))
private theorem b7_4 : band 7 4 1=true :=
  singleBand (k:=12) (by decide +kernel) (addPart p7_12_0 (addPart p7_12_31 (by unfold more;decide +kernel : more 7 12 43)))
private theorem b7_5 : band 7 5 1=true :=
  singleBand (k:=13) (by decide +kernel) (addPart p7_13_0 (addPart p7_13_14 (addPart p7_13_26 (by unfold more;decide +kernel : more 7 13 41))))
private theorem b7_6 : band 7 6 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p7_14_0 (addPart p7_14_9 (addPart p7_14_18 (addPart p7_14_24 (addPart p7_14_27 (by unfold more;decide +kernel : more 7 14 38))))))
private theorem b7_7 : band 7 7 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p7_15_0 (addPart p7_15_10 (addPart p7_15_17 (addPart p7_15_23 (addPart p7_15_29 (by unfold more;decide +kernel : more 7 15 35))))))
private theorem b7_8 : band 7 8 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p7_16_0 (addPart p7_16_15 (addPart p7_16_23 (by unfold more;decide +kernel : more 7 16 31))))
private theorem b7_9 : band 7 9 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p7_17_0 (addPart p7_17_16 (addPart p7_17_22 (by unfold more;decide +kernel : more 7 17 27))))
private theorem b7_10 : band 7 10 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p7_18_0 (addPart p7_18_14 (addPart p7_18_19 (by unfold more;decide +kernel : more 7 18 22))))
private theorem b7_11 : band 7 11 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p7_19_0 (addPart p7_19_15 (by unfold more;decide +kernel : more 7 19 17)))
private theorem b7_14 : band 7 14 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p7_24_0 (addPart p7_24_16 (by unfold more;decide +kernel : more 7 24 28)))
private theorem b7_15 : band 7 15 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p7_25_0 (addPart p7_25_10 (addPart p7_25_20 (by unfold more;decide +kernel : more 7 25 24))))
private theorem b7_16 : band 7 16 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p7_26_0 (addPart p7_26_8 (addPart p7_26_15 (by unfold more;decide +kernel : more 7 26 20))))
private theorem b7_17 : band 7 17 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p7_27_0 (addPart p7_27_7 (addPart p7_27_12 (by unfold more;decide +kernel : more 7 27 15))))
private theorem r7 : rest 7 0 :=
  (addBand b7_0 (addBand b7_1 (addBand b7_2 (addBand b7_3 (addBand b7_4 (addBand b7_5 (addBand b7_6 (addBand b7_7 (addBand b7_8 (addBand b7_9 (addBand b7_10 (addBand b7_11 (addBand b7_12 (addBand b7_13 (addBand b7_14 (addBand b7_15 (addBand b7_16 (addBand b7_17 (addBand b7_18 (addBand b7_19 (addBand b7_21 (addBand b7_22 (addBand b7_23 (addBand b7_24 (by unfold rest;decide +kernel : rest 7 48)))))))))))))))))))))))))
private theorem b8_3 : band 8 3 1=true :=
  singleBand (k:=12) (by decide +kernel) (addPart p8_12_0 (addPart p8_12_28 (by unfold more;decide +kernel : more 8 12 42)))
private theorem b8_4 : band 8 4 1=true :=
  singleBand (k:=13) (by decide +kernel) (addPart p8_13_0 (addPart p8_13_11 (addPart p8_13_20 (addPart p8_13_31 (by unfold more;decide +kernel : more 8 13 39)))))
private theorem b8_5 : band 8 5 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p8_14_0 (addPart p8_14_5 (addPart p8_14_12 (addPart p8_14_18 (addPart p8_14_23 (addPart p8_14_25 (addPart p8_14_29 (by unfold more;decide +kernel : more 8 14 36))))))))
private theorem b8_6 : band 8 6 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p8_15_0 (addPart p8_15_6 (addPart p8_15_11 (addPart p8_15_13 (addPart p8_15_18 (addPart p8_15_19 (addPart p8_15_24 (addPart p8_15_26 (by unfold more;decide +kernel : more 8 15 32)))))))))
private theorem b8_7 : band 8 7 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p8_16_0 (addPart p8_16_10 (addPart p8_16_16 (addPart p8_16_17 (addPart p8_16_18 (addPart p8_16_23 (by unfold more;decide +kernel : more 8 16 28)))))))
private theorem b8_8 : band 8 8 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p8_17_0 (addPart p8_17_15 (addPart p8_17_20 (by unfold more;decide +kernel : more 8 17 23))))
private theorem b8_13 : band 8 13 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p8_24_0 (addPart p8_24_11 (addPart p8_24_18 (by unfold more;decide +kernel : more 8 24 25))))
private theorem b8_14 : band 8 14 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p8_25_0 (addPart p8_25_3 (addPart p8_25_4 (addPart p8_25_10 (addPart p8_25_16 (by unfold more;decide +kernel : more 8 25 21))))))
private theorem b8_15 : band 8 15 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p8_26_0 (addPart p8_26_6 (addPart p8_26_13 (by unfold more;decide +kernel : more 8 26 16))))
private theorem r8 : rest 8 0 :=
  (addBand b8_0 (addBand b8_1 (addBand b8_3 (addBand b8_4 (addBand b8_5 (addBand b8_6 (addBand b8_7 (addBand b8_8 (addBand b8_9 (addBand b8_10 (addBand b8_12 (addBand b8_13 (addBand b8_14 (addBand b8_15 (addBand b8_16 (addBand b8_17 (addBand b8_20 (addBand b8_21 (addBand b8_23 (by unfold rest;decide +kernel : rest 8 47))))))))))))))))))))
private theorem b9_3 : band 9 3 1=true :=
  singleBand (k:=13) (by decide +kernel) (addPart p9_13_0 (addPart p9_13_15 (addPart p9_13_32 (by unfold more;decide +kernel : more 9 13 37))))
private theorem b9_4 : band 9 4 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p9_14_0 (addPart p9_14_9 (addPart p9_14_18 (addPart p9_14_25 (by unfold more;decide +kernel : more 9 14 33)))))
private theorem b9_5 : band 9 5 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p9_15_0 (addPart p9_15_10 (addPart p9_15_17 (addPart p9_15_23 (by unfold more;decide +kernel : more 9 15 29)))))
private theorem b9_6 : band 9 6 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p9_16_0 (addPart p9_16_10 (addPart p9_16_17 (by unfold more;decide +kernel : more 9 16 24))))
private theorem b9_7 : band 9 7 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p9_17_0 (addPart p9_17_16 (by unfold more;decide +kernel : more 9 17 19)))
private theorem b9_12 : band 9 12 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p9_24_0 (addPart p9_24_20 (by unfold more;decide +kernel : more 9 24 22)))
private theorem b9_13 : band 9 13 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p9_25_0 (addPart p9_25_10 (by unfold more;decide +kernel : more 9 25 17)))
private theorem r9 : rest 9 0 :=
  (addBand b9_0 (addBand b9_2 (addBand b9_3 (addBand b9_4 (addBand b9_5 (addBand b9_6 (addBand b9_7 (addBand b9_8 (addBand b9_11 (addBand b9_12 (addBand b9_13 (addBand b9_14 (addBand b9_19 (by unfold rest;decide +kernel : rest 9 46))))))))))))))
private theorem r11 : rest 11 0 :=
  (addBand b11_0 (addBand b11_4 (addBand b11_6 (addBand b11_9 (addBand b11_13 (addBand b11_16 (addBand b11_26 (by unfold rest;decide +kernel : rest 11 45))))))))
private theorem b12_3 : band 12 3 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p12_15_0 (addPart p12_15_18 (by unfold more;decide +kernel : more 12 15 41)))
private theorem b12_4 : band 12 4 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p12_16_0 (addPart p12_16_17 (by unfold more;decide +kernel : more 12 16 39)))
private theorem b12_5 : band 12 5 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p12_17_0 (addPart p12_17_16 (addPart p12_17_35 (by unfold more;decide +kernel : more 12 17 37))))
private theorem b12_6 : band 12 6 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p12_18_0 (addPart p12_18_17 (addPart p12_18_31 (by unfold more;decide +kernel : more 12 18 34))))
private theorem b12_11 : band 12 11 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p12_25_0 (addPart p12_25_22 (by unfold more;decide +kernel : more 12 25 32)))
private theorem b12_12 : band 12 12 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p12_26_0 (addPart p12_26_20 (by unfold more;decide +kernel : more 12 26 30)))
private theorem b12_13 : band 12 13 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p12_27_0 (addPart p12_27_19 (by unfold more;decide +kernel : more 12 27 27)))
private theorem b12_14 : band 12 14 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p12_28_0 (addPart p12_28_19 (by unfold more;decide +kernel : more 12 28 24)))
private theorem r12 : rest 12 0 :=
  (addBand b12_0 (addBand b12_2 (addBand b12_3 (addBand b12_4 (addBand b12_5 (addBand b12_6 (addBand b12_7 (addBand b12_8 (addBand b12_11 (addBand b12_12 (addBand b12_13 (addBand b12_14 (addBand b12_15 (addBand b12_18 (addBand b12_19 (addBand b12_20 (addBand b12_23 (by unfold rest;decide +kernel : rest 12 44))))))))))))))))))
private theorem b13_1 : band 13 1 1=true :=
  singleBand (k:=14) (by decide +kernel) (addPart p13_14_0 (addPart p13_14_25 (by unfold more;decide +kernel : more 13 14 42)))
private theorem b13_2 : band 13 2 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p13_15_0 (addPart p13_15_3 (addPart p13_15_4 (addPart p13_15_18 (addPart p13_15_25 (by unfold more;decide +kernel : more 13 15 40))))))
private theorem b13_3 : band 13 3 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p13_16_0 (addPart p13_16_2 (addPart p13_16_3 (addPart p13_16_10 (addPart p13_16_17 (addPart p13_16_18 (addPart p13_16_23 (addPart p13_16_29 (by unfold more;decide +kernel : more 13 16 38)))))))))
private theorem b13_4 : band 13 4 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p13_17_0 (addPart p13_17_2 (addPart p13_17_8 (addPart p13_17_15 (addPart p13_17_17 (addPart p13_17_22 (addPart p13_17_27 (by unfold more;decide +kernel : more 13 17 35))))))))
private theorem b13_5 : band 13 5 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p13_18_0 (addPart p13_18_7 (addPart p13_18_13 (addPart p13_18_15 (addPart p13_18_21 (addPart p13_18_26 (addPart p13_18_29 (by unfold more;decide +kernel : more 13 18 32))))))))
private theorem b13_6 : band 13 6 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p13_19_0 (addPart p13_19_12 (addPart p13_19_18 (by unfold more;decide +kernel : more 13 19 28))))
private theorem b13_10 : band 13 10 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p13_25_0 (addPart p13_25_16 (by unfold more;decide +kernel : more 13 25 31)))
private theorem b13_11 : band 13 11 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p13_26_0 (addPart p13_26_9 (addPart p13_26_18 (by unfold more;decide +kernel : more 13 26 28))))
private theorem b13_12 : band 13 12 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p13_27_0 (addPart p13_27_9 (addPart p13_27_20 (by unfold more;decide +kernel : more 13 27 25))))
private theorem b13_13 : band 13 13 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p13_28_0 (addPart p13_28_11 (by unfold more;decide +kernel : more 13 28 21)))
private theorem b13_17 : band 13 17 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p13_35_0 (addPart p13_35_10 (by unfold more;decide +kernel : more 13 35 22)))
private theorem b13_18 : band 13 18 1=true :=
  singleBand (k:=36) (by decide +kernel) (addPart p13_36_0 (addPart p13_36_3 (addPart p13_36_13 (by unfold more;decide +kernel : more 13 36 19))))
private theorem b13_19 : band 13 19 1=true :=
  singleBand (k:=37) (by decide +kernel) (addPart p13_37_0 (addPart p13_37_6 (by unfold more;decide +kernel : more 13 37 15)))
private theorem b13_20 : band 13 20 1=true :=
  singleBand (k:=38) (by decide +kernel) (addPart p13_38_0 (addPart p13_38_9 (by unfold more;decide +kernel : more 13 38 11)))
private theorem r13 : rest 13 0 :=
  (addBand b13_0 (addBand b13_1 (addBand b13_2 (addBand b13_3 (addBand b13_4 (addBand b13_5 (addBand b13_6 (addBand b13_7 (addBand b13_10 (addBand b13_11 (addBand b13_12 (addBand b13_13 (addBand b13_14 (addBand b13_15 (addBand b13_17 (addBand b13_18 (addBand b13_19 (addBand b13_20 (addBand b13_21 (addBand b13_24 (by unfold rest;decide +kernel : rest 13 43)))))))))))))))))))))
private theorem b14_1 : band 14 1 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p14_15_0 (addPart p14_15_4 (addPart p14_15_19 (addPart p14_15_29 (by unfold more;decide +kernel : more 14 15 39)))))
private theorem b14_2 : band 14 2 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p14_16_0 (addPart p14_16_2 (addPart p14_16_3 (addPart p14_16_4 (addPart p14_16_11 (addPart p14_16_17 (addPart p14_16_22 (addPart p14_16_23 (addPart p14_16_24 (addPart p14_16_28 (addPart p14_16_33 (by unfold more;decide +kernel : more 14 16 36))))))))))))
private theorem b14_3 : band 14 3 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p14_17_0 (addPart p14_17_1 (addPart p14_17_2 (addPart p14_17_3 (addPart p14_17_9 (addPart p14_17_10 (addPart p14_17_15 (addPart p14_17_16 (addPart p14_17_17 (addPart p14_17_21 (addPart p14_17_22 (addPart p14_17_23 (addPart p14_17_24 (addPart p14_17_28 (by unfold more;decide +kernel : more 14 17 33)))))))))))))))
private theorem b14_4 : band 14 4 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p14_18_0 (addPart p14_18_4 (addPart p14_18_6 (addPart p14_18_7 (addPart p14_18_8 (addPart p14_18_11 (addPart p14_18_14 (addPart p14_18_15 (addPart p14_18_16 (addPart p14_18_19 (addPart p14_18_20 (addPart p14_18_21 (addPart p14_18_22 (addPart p14_18_25 (addPart p14_18_26 (by unfold more;decide +kernel : more 14 18 29))))))))))))))))
private theorem b14_5 : band 14 5 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p14_19_0 (addPart p14_19_6 (addPart p14_19_11 (addPart p14_19_14 (addPart p14_19_18 (addPart p14_19_19 (addPart p14_19_20 (by unfold more;decide +kernel : more 14 19 25))))))))
private theorem b14_9 : band 14 9 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p14_25_0 (addPart p14_25_16 (by unfold more;decide +kernel : more 14 25 29)))
private theorem b14_10 : band 14 10 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p14_26_0 (addPart p14_26_9 (addPart p14_26_16 (by unfold more;decide +kernel : more 14 26 26))))
private theorem b14_11 : band 14 11 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p14_27_0 (addPart p14_27_7 (addPart p14_27_13 (addPart p14_27_15 (addPart p14_27_20 (by unfold more;decide +kernel : more 14 27 22))))))
private theorem b14_12 : band 14 12 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p14_28_0 (addPart p14_28_7 (addPart p14_28_12 (addPart p14_28_13 (addPart p14_28_16 (by unfold more;decide +kernel : more 14 28 18))))))
private theorem b14_13 : band 14 13 1=true :=
  singleBand (k:=29) (by decide +kernel) (addPart p14_29_0 (addPart p14_29_10 (by unfold more;decide +kernel : more 14 29 13)))
private theorem b14_16 : band 14 16 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p14_35_0 (addPart p14_35_15 (by unfold more;decide +kernel : more 14 35 20)))
private theorem b14_17 : band 14 17 1=true :=
  singleBand (k:=36) (by decide +kernel) (addPart p14_36_0 (addPart p14_36_8 (by unfold more;decide +kernel : more 14 36 16)))
private theorem b14_18 : band 14 18 1=true :=
  singleBand (k:=37) (by decide +kernel) (addPart p14_37_0 (addPart p14_37_7 (by unfold more;decide +kernel : more 14 37 12)))
private theorem r14 : rest 14 0 :=
  (addBand b14_0 (addBand b14_1 (addBand b14_2 (addBand b14_3 (addBand b14_4 (addBand b14_5 (addBand b14_6 (addBand b14_8 (addBand b14_9 (addBand b14_10 (addBand b14_11 (addBand b14_12 (addBand b14_13 (addBand b14_14 (addBand b14_16 (addBand b14_17 (addBand b14_18 (addBand b14_19 (addBand b14_20 (addBand b14_23 (by unfold rest;decide +kernel : rest 14 42)))))))))))))))))))))
private theorem b15_0 : band 15 0 1=true :=
  singleBand (k:=15) (by decide +kernel) (addPart p15_15_0 (addPart p15_15_25 (by unfold more;decide +kernel : more 15 15 37)))
private theorem b15_1 : band 15 1 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p15_16_0 (addPart p15_16_3 (addPart p15_16_11 (addPart p15_16_23 (addPart p15_16_29 (by unfold more;decide +kernel : more 15 16 34))))))
private theorem b15_2 : band 15 2 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p15_17_0 (addPart p15_17_1 (addPart p15_17_2 (addPart p15_17_3 (addPart p15_17_9 (addPart p15_17_10 (addPart p15_17_14 (addPart p15_17_16 (addPart p15_17_17 (addPart p15_17_21 (addPart p15_17_22 (addPart p15_17_23 (addPart p15_17_26 (addPart p15_17_27 (by unfold more;decide +kernel : more 15 17 30)))))))))))))))
private theorem b15_3 : band 15 3 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p15_18_0 (addPart p15_18_1 (addPart p15_18_4 (addPart p15_18_7 (addPart p15_18_8 (addPart p15_18_9 (addPart p15_18_12 (addPart p15_18_13 (addPart p15_18_14 (addPart p15_18_15 (addPart p15_18_16 (addPart p15_18_17 (addPart p15_18_20 (addPart p15_18_21 (addPart p15_18_22 (addPart p15_18_25 (by unfold more;decide +kernel : more 15 18 26)))))))))))))))))
private theorem b15_4 : band 15 4 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p15_19_0 (addPart p15_19_6 (addPart p15_19_7 (addPart p15_19_11 (addPart p15_19_14 (addPart p15_19_17 (by unfold more;decide +kernel : more 15 19 21)))))))
private theorem b15_7 : band 15 7 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p15_24_0 (addPart p15_24_21 (by unfold more;decide +kernel : more 15 24 30)))
private theorem b15_8 : band 15 8 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p15_25_0 (addPart p15_25_15 (addPart p15_25_22 (by unfold more;decide +kernel : more 15 25 27))))
private theorem b15_9 : band 15 9 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p15_26_0 (addPart p15_26_9 (addPart p15_26_20 (by unfold more;decide +kernel : more 15 26 23))))
private theorem b15_10 : band 15 10 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p15_27_0 (addPart p15_27_2 (addPart p15_27_7 (addPart p15_27_13 (addPart p15_27_17 (by unfold more;decide +kernel : more 15 27 19))))))
private theorem b15_11 : band 15 11 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p15_28_0 (addPart p15_28_4 (addPart p15_28_7 (addPart p15_28_11 (by unfold more;decide +kernel : more 15 28 14)))))
private theorem b15_15 : band 15 15 1=true :=
  singleBand (k:=35) (by decide +kernel) (addPart p15_35_0 (addPart p15_35_13 (by unfold more;decide +kernel : more 15 35 17)))
private theorem r15 : rest 15 0 :=
  (addBand b15_0 (addBand b15_1 (addBand b15_2 (addBand b15_3 (addBand b15_4 (addBand b15_5 (addBand b15_6 (addBand b15_7 (addBand b15_8 (addBand b15_9 (addBand b15_10 (addBand b15_11 (addBand b15_12 (addBand b15_13 (addBand b15_15 (addBand b15_16 (addBand b15_17 (addBand b15_21 (by unfold rest;decide +kernel : rest 15 41)))))))))))))))))))
private theorem b16_0 : band 16 0 1=true :=
  singleBand (k:=16) (by decide +kernel) (addPart p16_16_0 (addPart p16_16_18 (by unfold more;decide +kernel : more 16 16 31)))
private theorem b16_1 : band 16 1 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p16_17_0 (addPart p16_17_7 (addPart p16_17_14 (addPart p16_17_16 (addPart p16_17_21 (addPart p16_17_25 (by unfold more;decide +kernel : more 16 17 27)))))))
private theorem b16_2 : band 16 2 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p16_18_0 (addPart p16_18_4 (addPart p16_18_7 (addPart p16_18_8 (addPart p16_18_9 (addPart p16_18_13 (addPart p16_18_14 (addPart p16_18_15 (addPart p16_18_16 (addPart p16_18_19 (addPart p16_18_21 (by unfold more;decide +kernel : more 16 18 22))))))))))))
private theorem b16_3 : band 16 3 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p16_19_0 (addPart p16_19_5 (addPart p16_19_7 (addPart p16_19_11 (addPart p16_19_12 (addPart p16_19_15 (by unfold more;decide +kernel : more 16 19 17)))))))
private theorem b16_5 : band 16 5 1=true :=
  singleBand (k:=23) (by decide +kernel) (addPart p16_23_0 (addPart p16_23_22 (by unfold more;decide +kernel : more 16 23 31)))
private theorem b16_6 : band 16 6 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p16_24_0 (addPart p16_24_12 (addPart p16_24_23 (by unfold more;decide +kernel : more 16 24 28))))
private theorem b16_7 : band 16 7 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p16_25_0 (addPart p16_25_10 (addPart p16_25_21 (by unfold more;decide +kernel : more 16 25 24))))
private theorem b16_8 : band 16 8 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p16_26_0 (addPart p16_26_7 (by unfold more;decide +kernel : more 16 26 20)))
private theorem b16_9 : band 16 9 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p16_27_0 (addPart p16_27_6 (by unfold more;decide +kernel : more 16 27 15)))
private theorem b16_10 : band 16 10 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p16_28_0 (addPart p16_28_5 (by unfold more;decide +kernel : more 16 28 10)))
private theorem r16 : rest 16 0 :=
  (addBand b16_0 (addBand b16_1 (addBand b16_2 (addBand b16_3 (addBand b16_4 (addBand b16_5 (addBand b16_6 (addBand b16_7 (addBand b16_8 (addBand b16_9 (addBand b16_10 (addBand b16_11 (addBand b16_13 (addBand b16_14 (addBand b16_15 (addBand b16_16 (by unfold rest;decide +kernel : rest 16 40)))))))))))))))))
private theorem b17_0 : band 17 0 1=true :=
  singleBand (k:=17) (by decide +kernel) (addPart p17_17_0 (addPart p17_17_16 (by unfold more;decide +kernel : more 17 17 23)))
private theorem b17_1 : band 17 1 1=true :=
  singleBand (k:=18) (by decide +kernel) (addPart p17_18_0 (addPart p17_18_7 (addPart p17_18_13 (by unfold more;decide +kernel : more 17 18 18))))
private theorem b17_2 : band 17 2 1=true :=
  singleBand (k:=19) (by decide +kernel) (addPart p17_19_0 (addPart p17_19_5 (by unfold more;decide +kernel : more 17 19 12)))
private theorem b17_4 : band 17 4 1=true :=
  singleBand (k:=23) (by decide +kernel) (addPart p17_23_0 (addPart p17_23_18 (by unfold more;decide +kernel : more 17 23 29)))
private theorem b17_5 : band 17 5 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p17_24_0 (addPart p17_24_8 (addPart p17_24_17 (addPart p17_24_22 (by unfold more;decide +kernel : more 17 24 25)))))
private theorem b17_6 : band 17 6 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p17_25_0 (addPart p17_25_4 (addPart p17_25_10 (addPart p17_25_16 (by unfold more;decide +kernel : more 17 25 21)))))
private theorem b17_7 : band 17 7 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p17_26_0 (addPart p17_26_8 (by unfold more;decide +kernel : more 17 26 16)))
private theorem r17 : rest 17 0 :=
  (addBand b17_0 (addBand b17_1 (addBand b17_2 (addBand b17_3 (addBand b17_4 (addBand b17_5 (addBand b17_6 (addBand b17_7 (addBand b17_8 (addBand b17_9 (addBand b17_11 (addBand b17_12 (addBand b17_13 (addBand b17_15 (by unfold rest;decide +kernel : rest 17 39)))))))))))))))
private theorem b18_3 : band 18 3 1=true :=
  singleBand (k:=23) (by decide +kernel) (addPart p18_23_0 (addPart p18_23_16 (by unfold more;decide +kernel : more 18 23 26)))
private theorem b18_4 : band 18 4 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p18_24_0 (addPart p18_24_5 (addPart p18_24_14 (addPart p18_24_18 (by unfold more;decide +kernel : more 18 24 22)))))
private theorem b18_5 : band 18 5 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p18_25_0 (addPart p18_25_3 (addPart p18_25_4 (addPart p18_25_10 (addPart p18_25_13 (by unfold more;decide +kernel : more 18 25 17))))))
private theorem b18_6 : band 18 6 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p18_26_0 (addPart p18_26_5 (by unfold more;decide +kernel : more 18 26 12)))
private theorem r18 : rest 18 0 :=
  (addBand b18_0 (addBand b18_1 (addBand b18_2 (addBand b18_3 (addBand b18_4 (addBand b18_5 (addBand b18_6 (addBand b18_7 (addBand b18_11 (by unfold rest;decide +kernel : rest 18 38))))))))))
private theorem b19_3 : band 19 3 1=true :=
  singleBand (k:=24) (by decide +kernel) (addPart p19_24_0 (addPart p19_24_11 (by unfold more;decide +kernel : more 19 24 18)))
private theorem b19_4 : band 19 4 1=true :=
  singleBand (k:=25) (by decide +kernel) (addPart p19_25_0 (addPart p19_25_8 (by unfold more;decide +kernel : more 19 25 13)))
private theorem r19 : rest 19 0 :=
  (addBand b19_0 (addBand b19_2 (addBand b19_3 (addBand b19_4 (addBand b19_5 (by unfold rest;decide +kernel : rest 19 37))))))
private theorem r22 : rest 22 0 :=
  (addBand b22_0 (addBand b22_4 (addBand b22_10 (by unfold rest;decide +kernel : rest 22 36))))
private theorem b23_3 : band 23 3 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p23_26_0 (addPart p23_26_24 (by unfold more;decide +kernel : more 23 26 26)))
private theorem r23 : rest 23 0 :=
  (addBand b23_0 (addBand b23_2 (addBand b23_3 (addBand b23_4 (addBand b23_5 (addBand b23_7 (addBand b23_11 (by unfold rest;decide +kernel : rest 23 35))))))))
private theorem b24_2 : band 24 2 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p24_26_0 (addPart p24_26_9 (by unfold more;decide +kernel : more 24 26 23)))
private theorem b24_3 : band 24 3 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p24_27_0 (addPart p24_27_8 (by unfold more;decide +kernel : more 24 27 19)))
private theorem b24_4 : band 24 4 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p24_28_0 (addPart p24_28_10 (by unfold more;decide +kernel : more 24 28 14)))
private theorem r24 : rest 24 0 :=
  (addBand b24_0 (addBand b24_1 (addBand b24_2 (addBand b24_3 (addBand b24_4 (addBand b24_5 (addBand b24_8 (addBand b24_11 (by unfold rest;decide +kernel : rest 24 34)))))))))
private theorem b25_1 : band 25 1 1=true :=
  singleBand (k:=26) (by decide +kernel) (addPart p25_26_0 (addPart p25_26_13 (by unfold more;decide +kernel : more 25 26 20)))
private theorem b25_2 : band 25 2 1=true :=
  singleBand (k:=27) (by decide +kernel) (addPart p25_27_0 (addPart p25_27_2 (addPart p25_27_8 (by unfold more;decide +kernel : more 25 27 15))))
private theorem b25_3 : band 25 3 1=true :=
  singleBand (k:=28) (by decide +kernel) (addPart p25_28_0 (addPart p25_28_6 (by unfold more;decide +kernel : more 25 28 10)))
private theorem r25 : rest 25 0 :=
  (addBand b25_0 (addBand b25_1 (addBand b25_2 (addBand b25_3 (addBand b25_4 (addBand b25_7 (by unfold rest;decide +kernel : rest 25 33)))))))
private theorem r26 : rest 26 0 :=
  (addBand b26_0 (addBand b26_1 (addBand b26_2 (addBand b26_5 (by unfold rest;decide +kernel : rest 26 32)))))
private theorem r27 : rest 27 0 :=
  (addBand b27_0 (addBand b27_6 (by unfold rest;decide +kernel : rest 27 31)))
private theorem r28 : rest 28 0 :=
  (addBand b28_0 (by unfold rest;decide +kernel : rest 28 30))
private theorem r29 : rest 29 0 :=
  (addBand b29_0 (by unfold rest;decide +kernel : rest 29 29))
private theorem r33 : rest 33 0 :=
  (addBand b33_0 (by unfold rest;decide +kernel : rest 33 28))
private theorem r34 : rest 34 0 :=
  (addBand b34_0 (by unfold rest;decide +kernel : rest 34 27))
private theorem r35 : rest 35 0 :=
  (addBand b35_0 (by unfold rest;decide +kernel : rest 35 26))
private theorem r36 : rest 36 0 :=
  (addBand b36_0 (by unfold rest;decide +kernel : rest 36 25))
private theorem r37 : rest 37 0 :=
  (addBand b37_0 (by unfold rest;decide +kernel : rest 37 24))
private theorem r38 : rest 38 0 :=
  (addBand b38_0 (by unfold rest;decide +kernel : rest 38 23))
private theorem r39 : rest 39 0 :=
  (addBand b39_0 (by unfold rest;decide +kernel : rest 39 22))
private theorem r44 : rest 44 0 :=
  (addBand b44_0 (by unfold rest;decide +kernel : rest 44 21))
private theorem r45 : rest 45 0 :=
  (addBand b45_0 (by unfold rest;decide +kernel : rest 45 20))
private theorem r46 : rest 46 0 :=
  (addBand b46_0 (by unfold rest;decide +kernel : rest 46 19))
private theorem r47 : rest 47 0 :=
  (addBand b47_0 (by unfold rest;decide +kernel : rest 47 18))
private theorem r48 : rest 48 0 :=
  (addBand b48_0 (by unfold rest;decide +kernel : rest 48 17))
private theorem r49 : rest 49 0 :=
  (addBand b49_0 (by unfold rest;decide +kernel : rest 49 16))
private theorem r55 : rest 55 0 :=
  (addBand b55_0 (by unfold rest;decide +kernel : rest 55 15))
private theorem r56 : rest 56 0 :=
  (addBand b56_0 (by unfold rest;decide +kernel : rest 56 14))
private theorem r57 : rest 57 0 :=
  (addBand b57_0 (by unfold rest;decide +kernel : rest 57 13))
private theorem r58 : rest 58 0 :=
  (addBand b58_0 (by unfold rest;decide +kernel : rest 58 12))
private theorem r59 : rest 59 0 :=
  (addBand b59_0 (by unfold rest;decide +kernel : rest 59 11))
private theorem r66 : rest 66 0 :=
  (addBand b66_0 (by unfold rest;decide +kernel : rest 66 10))
private theorem r67 : rest 67 0 :=
  (addBand b67_0 (by unfold rest;decide +kernel : rest 67 9))
private theorem r68 : rest 68 0 :=
  (addBand b68_0 (by unfold rest;decide +kernel : rest 68 8))
private theorem r69 : rest 69 0 :=
  (addBand b69_0 (by unfold rest;decide +kernel : rest 69 7))
private theorem r77 : rest 77 0 :=
  (addBand b77_0 (by unfold rest;decide +kernel : rest 77 6))
private theorem r78 : rest 78 0 :=
  (addBand b78_0 (by unfold rest;decide +kernel : rest 78 5))
private theorem r79 : rest 79 0 :=
  (addBand b79_0 (by unfold rest;decide +kernel : rest 79 4))
private theorem r88 : rest 88 0 :=
  (addBand b88_0 (by unfold rest;decide +kernel : rest 88 3))
private theorem r89 : rest 89 0 :=
  (addBand b89_0 (by unfold rest;decide +kernel : rest 89 2))
private theorem r99 : rest 99 0 :=
  (addBand b99_0 (by unfold rest;decide +kernel : rest 99 1))
theorem checked : complete := by
  intro i hi
  have l : choices 0=[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,22,23,24,25,26,27,28,29,33,34,35,36,37,38,39,44,45,46,47,48,49,55,56,57,58,59,66,67,68,69,77,78,79,88,89,99] := by decide +kernel
  rw [l] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r66
  · exact r67
  · exact r68
  · exact r69
  · exact r77
  · exact r78
  · exact r79
  · exact r88
  · exact r89
  · exact r99
#print axioms checked
end Packed.Fast
