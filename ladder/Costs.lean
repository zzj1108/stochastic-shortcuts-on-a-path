import Charts
import Cubic
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
namespace Ladder
attribute [local irreducible] cost
theorem cost00 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t)]=interp 24432 53676 100032 167436 t := by
  simpa only [bill,net,Line.atK,last,f00,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert00 val00_3 val00_4 val00_5 val00_6 u)

theorem cost01 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,7*t+1)]=interp 22716 50220 93972 157740 t := by
  simpa only [bill,net,Line.atK,last,f01,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert01 val01_3 val01_4 val01_5 val01_6 u)

theorem cost02 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(3*t,7*t+1)]=interp 23820 52620 98412 165132 t := by
  simpa only [bill,net,Line.atK,last,f02,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert02 val02_3 val02_4 val02_5 val02_6 u)

theorem cost03 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t),(t,7*t+1)]=interp 18144 39444 72972 121488 t := by
  simpa only [bill,net,Line.atK,last,f03,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert03 val03_3 val03_4 val03_5 val03_6 u)

theorem cost04 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t),(3*t,7*t+1)]=interp 19044 41580 77172 128796 t := by
  simpa only [bill,net,Line.atK,last,f04,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert04 val04_3 val04_4 val04_5 val04_6 u)

theorem cost05 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,7*t+1),(3*t,7*t+1)]=interp 18612 40236 74172 123180 t := by
  simpa only [bill,net,Line.atK,last,f05,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert05 val05_3 val05_4 val05_5 val05_6 u)

theorem cost06 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t),(t,7*t+1),(3*t,7*t+1)]=interp 15516 32976 59988 98592 t := by
  simpa only [bill,net,Line.atK,last,f06,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert06 val06_3 val06_4 val06_5 val06_6 u)

theorem cost07 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(3*t+1,7*t+1)]=interp 24432 53676 100032 167436 t := by
  simpa only [bill,net,Line.atK,last,f07,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert07 val07_3 val07_4 val07_5 val07_6 u)

theorem cost08 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t),(3*t+1,7*t+1)]=interp 19104 41664 77280 128928 t := by
  simpa only [bill,net,Line.atK,last,f08,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert08 val08_3 val08_4 val08_5 val08_6 u)

theorem cost09 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,7*t+1),(3*t+1,7*t+1)]=interp 18144 39444 72972 121488 t := by
  simpa only [bill,net,Line.atK,last,f09,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert09 val09_3 val09_4 val09_5 val09_6 u)

theorem cost10 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t),(t,7*t+1),(3*t+1,7*t+1)]=interp 15552 33024 60048 98664 t := by
  simpa only [bill,net,Line.atK,last,f10,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert10 val10_3 val10_4 val10_5 val10_6 u)

theorem cost11 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+(-1),5*t)]=interp 24828 54348 101052 168876 t := by
  simpa only [bill,net,Line.atK,last,f11,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert11 val11_3 val11_4 val11_5 val11_6 u)

theorem cost12 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+(-1),7*t+1)]=interp 23112 50916 95052 159288 t := by
  simpa only [bill,net,Line.atK,last,f12,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert12 val12_3 val12_4 val12_5 val12_6 u)

theorem cost13 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+(-1),5*t),(t+(-1),7*t+1)]=interp 18612 40212 74112 123072 t := by
  simpa only [bill,net,Line.atK,last,f13,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert13 val13_3 val13_4 val13_5 val13_6 u)

theorem cost14 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+(-1),5*t),(3*t,7*t+1)]=interp 19116 41676 77292 128940 t := by
  simpa only [bill,net,Line.atK,last,f14,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert14 val14_3 val14_4 val14_5 val14_6 u)

theorem cost15 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+(-1),7*t+1),(3*t,7*t+1)]=interp 18468 40020 73872 122784 t := by
  simpa only [bill,net,Line.atK,last,f15,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert15 val15_3 val15_4 val15_5 val15_6 u)

theorem cost16 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+(-1),5*t),(t+(-1),7*t+1),(3*t,7*t+1)]=interp 15492 32916 59880 98424 t := by
  simpa only [bill,net,Line.atK,last,f16,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert16 val16_3 val16_4 val16_5 val16_6 u)

theorem cost17 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+1,5*t)]=interp 24420 53508 99636 166740 t := by
  simpa only [bill,net,Line.atK,last,f17,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert17 val17_3 val17_4 val17_5 val17_6 u)

theorem cost18 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+1,7*t+1)]=interp 22428 49668 93072 156408 t := by
  simpa only [bill,net,Line.atK,last,f18,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert18 val18_3 val18_4 val18_5 val18_6 u)

theorem cost19 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+1,5*t),(t+1,7*t+1)]=interp 18048 39168 72444 120636 t := by
  simpa only [bill,net,Line.atK,last,f19,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert19 val19_3 val19_4 val19_5 val19_6 u)

theorem cost20 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+1,5*t),(3*t,7*t+1)]=interp 19260 41868 77532 129228 t := by
  simpa only [bill,net,Line.atK,last,f20,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert20 val20_3 val20_4 val20_5 val20_6 u)

theorem cost21 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+1,7*t+1),(3*t,7*t+1)]=interp 18936 40692 74772 123936 t := by
  simpa only [bill,net,Line.atK,last,f21,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert21 val21_3 val21_4 val21_5 val21_6 u)

theorem cost22 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t+1,5*t),(t+1,7*t+1),(3*t,7*t+1)]=interp 15756 33312 60432 99156 t := by
  simpa only [bill,net,Line.atK,last,f22,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert22 val22_3 val22_4 val22_5 val22_6 u)

theorem cost23 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(3*t+2,7*t+1)]=interp 25260 55020 102012 170172 t := by
  simpa only [bill,net,Line.atK,last,f23,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert23 val23_3 val23_4 val23_5 val23_6 u)

theorem cost24 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,5*t),(3*t+2,7*t+1)]=interp 19080 41592 77136 128688 t := by
  simpa only [bill,net,Line.atK,last,f24,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert24 val24_3 val24_4 val24_5 val24_6 u)

theorem cost25 {t : ℤ} (u : 2≤t) :
    72*cost (8*t+2) [(t,7*t+1),(3*t+2,7*t+1)]=interp 18036 39132 72372 120516 t := by
  simpa only [bill,net,Line.atK,last,f25,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert25 val25_3 val25_4 val25_5 val25_6 u)

theorem cost26 {t : ℤ} (u : 3≤t) :
    72*cost (8*t+2) [(t,5*t),(t,7*t+1),(3*t+2,7*t+1)]=interp 15780 33324 60420 99108 t := by
  simpa only [bill,net,Line.atK,last,f26,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=last) cert26 val26_3 val26_4 val26_5 val26_6 u)

theorem cost27 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,200*t)]=interp 1143439692 2704515852 5275396812 9107986572 t := by
  simpa only [bill,net,Line.atK,far,f27,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert27 val27_3 val27_4 val27_5 val27_6 u)

theorem cost28 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,280*t+1)]=interp 1093669452 2587365132 5047550412 8715377292 t := by
  simpa only [bill,net,Line.atK,far,f28,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert28 val28_3 val28_4 val28_5 val28_6 u)

theorem cost29 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(120*t,280*t+1)]=interp 1142572812 2702976012 5272992012 9104524812 t := by
  simpa only [bill,net,Line.atK,far,f29,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert29 val29_3 val29_4 val29_5 val29_6 u)

theorem cost30 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,200*t),(40*t,280*t+1)]=interp 803448252 1899385932 3703784412 6393283692 t := by
  simpa only [bill,net,Line.atK,far,f30,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert30 val30_3 val30_4 val30_5 val30_6 u)

theorem cost31 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,200*t),(120*t,280*t+1)]=interp 865400652 2046385932 3991070412 6889918092 t := by
  simpa only [bill,net,Line.atK,far,f31,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert31 val31_3 val31_4 val31_5 val31_6 u)

theorem cost32 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,280*t+1),(120*t,280*t+1)]=interp 804056652 1900465932 3705470412 6395710092 t := by
  simpa only [bill,net,Line.atK,far,f32,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert32 val32_3 val32_4 val32_5 val32_6 u)

theorem cost33 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,200*t),(40*t,280*t+1),(120*t,280*t+1)]=interp 597543408 1410458928 2747841648 4740251568 t := by
  simpa only [bill,net,Line.atK,far,f33,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert33 val33_3 val33_4 val33_5 val33_6 u)

theorem cost34 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(42*t,200*t)]=interp 1140536460 2697618516 5261907192 9084655488 t := by
  simpa only [bill,net,Line.atK,far,f34,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert34 val34_3 val34_4 val34_5 val34_6 u)

theorem cost35 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(42*t,280*t+1)]=interp 1090191444 2579115756 5031432252 8687518092 t := by
  simpa only [bill,net,Line.atK,far,f35,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert35 val35_3 val35_4 val35_5 val35_6 u)

theorem cost36 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(42*t,200*t),(42*t,280*t+1)]=interp 800527704 1892457828 3690246732 6369883416 t := by
  simpa only [bill,net,Line.atK,far,f36,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert36 val36_3 val36_4 val36_5 val36_6 u)

theorem cost37 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(42*t,200*t),(120*t,280*t+1)]=interp 865527288 2046672252 3991612992 6890836212 t := by
  simpa only [bill,net,Line.atK,far,f37,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert37 val37_3 val37_4 val37_5 val37_6 u)

theorem cost38 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(42*t,280*t+1),(120*t,280*t+1)]=interp 804838164 1902292716 3709008252 6401788812 t := by
  simpa only [bill,net,Line.atK,far,f38,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert38 val38_3 val38_4 val38_5 val38_6 u)

theorem cost39 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(42*t,200*t),(42*t,280*t+1),(120*t,280*t+1)]=interp 598299036 1412239680 2751307548 4746226680 t := by
  simpa only [bill,net,Line.atK,far,f39,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert39 val39_3 val39_4 val39_5 val39_6 u)

theorem cost40 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(122*t,280*t+1)]=interp 1147851444 2715477996 5297397852 9146684172 t := by
  simpa only [bill,net,Line.atK,far,f40,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert40 val40_3 val40_4 val40_5 val40_6 u)

theorem cost41 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,200*t),(122*t,280*t+1)]=interp 864571608 2044311804 3986892072 6882551556 t := by
  simpa only [bill,net,Line.atK,far,f41,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert41 val41_3 val41_4 val41_5 val41_6 u)

theorem cost42 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,280*t+1),(122*t,280*t+1)]=interp 800509932 1892064012 3689066412 6367370892 t := by
  simpa only [bill,net,Line.atK,far,f42,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert42 val42_3 val42_4 val42_5 val42_6 u)

theorem cost43 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(40*t,200*t),(40*t,280*t+1),(122*t,280*t+1)]=interp 597660120 1410743208 2748405828 4741236780 t := by
  simpa only [bill,net,Line.atK,far,f43,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert43 val43_3 val43_4 val43_5 val43_6 u)

theorem cost44 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(38*t,200*t)]=interp 1146706344 2712274308 5290567932 9134222856 t := by
  simpa only [bill,net,Line.atK,far,f44,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert44 val44_3 val44_4 val44_5 val44_6 u)

theorem cost45 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(38*t,280*t+1)]=interp 1097432796 2596290732 5064989172 8745518316 t := by
  simpa only [bill,net,Line.atK,far,f45,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert45 val45_3 val45_4 val45_5 val45_6 u)

theorem cost46 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(38*t,200*t),(38*t,280*t+1)]=interp 806732220 1907175156 3719003592 6419589168 t := by
  simpa only [bill,net,Line.atK,far,f46,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert46 val46_3 val46_4 val46_5 val46_6 u)

theorem cost47 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(38*t,200*t),(120*t,280*t+1)]=interp 864685704 2044607748 3987499932 6883636296 t := by
  simpa only [bill,net,Line.atK,far,f47,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert47 val47_3 val47_4 val47_5 val47_6 u)

theorem cost48 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(38*t,280*t+1),(120*t,280*t+1)]=interp 803715996 1899684012 3703973172 6393157356 t := by
  simpa only [bill,net,Line.atK,far,f48,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert48 val48_3 val48_4 val48_5 val48_6 u)

theorem cost49 {t : ℤ} (u : 2≤t) :
    72*cost (320*t+2) [(38*t,200*t),(38*t,280*t+1),(120*t,280*t+1)]=interp 597228636 1409723040 2746416348 4737802440 t := by
  simpa only [bill,net,Line.atK,far,f49,List.map_cons,List.map_nil,one_mul,add_zero] using
    (evaluate (cap:=far) cert49 val49_3 val49_4 val49_5 val49_6 u)

end Ladder
