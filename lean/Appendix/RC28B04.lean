import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private def cols4_0 : List Nat := columnHints% 28 6 19
private theorem check4_0 : sample.check ((6,19),1276) entries=true := by
  apply check_from_cache sample ((6,19),1276) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 28 6 20
private theorem check4_1 : sample.check ((6,20),1323) entries=true := by
  apply check_from_cache sample ((6,20),1323) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 28 6 21
private theorem check4_2 : sample.check ((6,21),1344) entries=true := by
  apply check_from_cache sample ((6,21),1344) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 28 6 22
private theorem check4_3 : sample.check ((6,22),1358) entries=true := by
  apply check_from_cache sample ((6,22),1358) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 28 6 23
private theorem check4_4 : sample.check ((6,23),1344) entries=true := by
  apply check_from_cache sample ((6,23),1344) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 28 6 24
private theorem check4_5 : sample.check ((6,24),1320) entries=true := by
  apply check_from_cache sample ((6,24),1320) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 28 6 25
private theorem check4_6 : sample.check ((6,25),1266) entries=true := by
  apply check_from_cache sample ((6,25),1266) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 28 6 26
private theorem check4_7 : sample.check ((6,26),1199) entries=true := by
  apply check_from_cache sample ((6,26),1199) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 28 7 18
private theorem check4_8 : sample.check ((7,18),1180) entries=true := by
  apply check_from_cache sample ((7,18),1180) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 28 7 19
private theorem check4_9 : sample.check ((7,19),1247) entries=true := by
  apply check_from_cache sample ((7,19),1247) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 28 7 20
private theorem check4_10 : sample.check ((7,20),1288) entries=true := by
  apply check_from_cache sample ((7,20),1288) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 28 7 21
private theorem check4_11 : sample.check ((7,21),1323) entries=true := by
  apply check_from_cache sample ((7,21),1323) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,19),1276) entries && (sample.check ((6,20),1323) entries && (sample.check ((6,21),1344) entries && (sample.check ((6,22),1358) entries && (sample.check ((6,23),1344) entries && (sample.check ((6,24),1320) entries && (sample.check ((6,25),1266) entries && (sample.check ((6,26),1199) entries && (sample.check ((7,18),1180) entries && (sample.check ((7,19),1247) entries && (sample.check ((7,20),1288) entries && (sample.check ((7,21),1323) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N28
