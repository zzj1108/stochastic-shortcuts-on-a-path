import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols4_0 : List Nat := columnHints% 34 3 18
private theorem check4_0 : sample.check ((3,18),1806) entries=true := by
  apply check_from_cache sample ((3,18),1806) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 34 3 19
private theorem check4_1 : sample.check ((3,19),1922) entries=true := by
  apply check_from_cache sample ((3,19),1922) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 34 3 20
private theorem check4_2 : sample.check ((3,20),2016) entries=true := by
  apply check_from_cache sample ((3,20),2016) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 34 3 21
private theorem check4_3 : sample.check ((3,21),2112) entries=true := by
  apply check_from_cache sample ((3,21),2112) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 34 3 22
private theorem check4_4 : sample.check ((3,22),2184) entries=true := by
  apply check_from_cache sample ((3,22),2184) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 34 3 23
private theorem check4_5 : sample.check ((3,23),2255) entries=true := by
  apply check_from_cache sample ((3,23),2255) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 34 3 24
private theorem check4_6 : sample.check ((3,24),2300) entries=true := by
  apply check_from_cache sample ((3,24),2300) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 34 3 25
private theorem check4_7 : sample.check ((3,25),2341) entries=true := by
  apply check_from_cache sample ((3,25),2341) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 34 3 26
private theorem check4_8 : sample.check ((3,26),2354) entries=true := by
  apply check_from_cache sample ((3,26),2354) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 34 3 27
private theorem check4_9 : sample.check ((3,27),2360) entries=true := by
  apply check_from_cache sample ((3,27),2360) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 34 3 28
private theorem check4_10 : sample.check ((3,28),2336) entries=true := by
  apply check_from_cache sample ((3,28),2336) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 34 3 29
private theorem check4_11 : sample.check ((3,29),2302) entries=true := by
  apply check_from_cache sample ((3,29),2302) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,18),1806) entries && (sample.check ((3,19),1922) entries && (sample.check ((3,20),2016) entries && (sample.check ((3,21),2112) entries && (sample.check ((3,22),2184) entries && (sample.check ((3,23),2255) entries && (sample.check ((3,24),2300) entries && (sample.check ((3,25),2341) entries && (sample.check ((3,26),2354) entries && (sample.check ((3,27),2360) entries && (sample.check ((3,28),2336) entries && (sample.check ((3,29),2302) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N34
