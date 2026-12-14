import Coverage
import Case9_00
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Packed
private theorem row9_0 : upto (fun j => part 9 L9 0 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 0 j = true))) bound9_0_0) bound9_0_1)
private theorem row9_1 : upto (fun j => part 9 L9 1 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 1 j = true))) bound9_1_0) bound9_1_1)
private theorem row9_2 : upto (fun j => part 9 L9 2 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 2 j = true))) bound9_2_0) bound9_2_1)
private theorem row9_3 : upto (fun j => part 9 L9 3 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 3 j = true))) bound9_3_0) bound9_3_1)
private theorem row9_4 : upto (fun j => part 9 L9 4 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 4 j = true))) bound9_4_0) bound9_4_1)
private theorem row9_5 : upto (fun j => part 9 L9 5 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 5 j = true))) bound9_5_0) bound9_5_1)
private theorem row9_6 : upto (fun j => part 9 L9 6 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 6 j = true))) bound9_6_0) bound9_6_1)
private theorem row9_7 : upto (fun j => part 9 L9 7 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 7 j = true))) bound9_7_0) bound9_7_1)
private theorem row9_8 : upto (fun j => part 9 L9 8 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 8 j = true))) bound9_8_0) bound9_8_1)
private theorem row9_9 : upto (fun j => part 9 L9 9 j = true) 2 :=
  (grow (grow (empty (f := (fun j => part 9 L9 9 j = true))) bound9_9_0) bound9_9_1)
private theorem row9_10 : upto (fun j => part 9 L9 10 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 10 j = true))) bound9_10_0)
private theorem row9_11 : upto (fun j => part 9 L9 11 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 11 j = true))) bound9_11_0)
private theorem row9_12 : upto (fun j => part 9 L9 12 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 12 j = true))) bound9_12_0)
private theorem row9_13 : upto (fun j => part 9 L9 13 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 13 j = true))) bound9_13_0)
private theorem row9_14 : upto (fun j => part 9 L9 14 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 14 j = true))) bound9_14_0)
private theorem row9_15 : upto (fun j => part 9 L9 15 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 15 j = true))) bound9_15_0)
private theorem row9_16 : upto (fun j => part 9 L9 16 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 16 j = true))) bound9_16_0)
private theorem row9_17 : upto (fun j => part 9 L9 17 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 17 j = true))) bound9_17_0)
private theorem row9_18 : upto (fun j => part 9 L9 18 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 18 j = true))) bound9_18_0)
private theorem row9_19 : upto (fun j => part 9 L9 19 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 19 j = true))) bound9_19_0)
private theorem row9_20 : upto (fun j => part 9 L9 20 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 20 j = true))) bound9_20_0)
private theorem row9_21 : upto (fun j => part 9 L9 21 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 21 j = true))) bound9_21_0)
private theorem row9_22 : upto (fun j => part 9 L9 22 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 22 j = true))) bound9_22_0)
private theorem row9_23 : upto (fun j => part 9 L9 23 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 23 j = true))) bound9_23_0)
private theorem row9_24 : upto (fun j => part 9 L9 24 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 24 j = true))) bound9_24_0)
private theorem row9_25 : upto (fun j => part 9 L9 25 j = true) 1 :=
  (grow (empty (f := (fun j => part 9 L9 25 j = true))) bound9_25_0)
theorem census9 : covers 9 L9 := by
  apply cover (m:=28) (by decide) (by decide)
  exact (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (empty (f := (fun i => upto (fun j => part 9 L9 i j = true) ((28-3-i)/16+1)))) row9_0) row9_1) row9_2) row9_3) row9_4) row9_5) row9_6) row9_7) row9_8) row9_9) row9_10) row9_11) row9_12) row9_13) row9_14) row9_15) row9_16) row9_17) row9_18) row9_19) row9_20) row9_21) row9_22) row9_23) row9_24) row9_25)
end Packed
