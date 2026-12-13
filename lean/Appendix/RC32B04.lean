import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private def cols4_0 : List Nat := columnHints% 32 7 25
private theorem check4_0 : sample.check ((7,25),2052) entries=true := by
  apply check_from_cache sample ((7,25),2052) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 32 7 26
private theorem check4_1 : sample.check ((7,26),2040) entries=true := by
  apply check_from_cache sample ((7,26),2040) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 32 7 27
private theorem check4_2 : sample.check ((7,27),2017) entries=true := by
  apply check_from_cache sample ((7,27),2017) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 32 7 28
private theorem check4_3 : sample.check ((7,28),1960) entries=true := by
  apply check_from_cache sample ((7,28),1960) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 32 7 29
private theorem check4_4 : sample.check ((7,29),1889) entries=true := by
  apply check_from_cache sample ((7,29),1889) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_5 : sample.check ((8,21),1828) entries=true := by decide +kernel
private def cols4_6 : List Nat := columnHints% 32 8 22
private theorem check4_6 : sample.check ((8,22),1909) entries=true := by
  apply check_from_cache sample ((8,22),1909) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 32 8 23
private theorem check4_7 : sample.check ((8,23),1960) entries=true := by
  apply check_from_cache sample ((8,23),1960) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 32 8 24
private theorem check4_8 : sample.check ((8,24),2004) entries=true := by
  apply check_from_cache sample ((8,24),2004) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 32 8 25
private theorem check4_9 : sample.check ((8,25),2016) entries=true := by
  apply check_from_cache sample ((8,25),2016) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 32 8 26
private theorem check4_10 : sample.check ((8,26),2018) entries=true := by
  apply check_from_cache sample ((8,26),2018) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 32 8 27
private theorem check4_11 : sample.check ((8,27),1986) entries=true := by
  apply check_from_cache sample ((8,27),1986) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,25),2052) entries && (sample.check ((7,26),2040) entries && (sample.check ((7,27),2017) entries && (sample.check ((7,28),1960) entries && (sample.check ((7,29),1889) entries && (sample.check ((8,21),1828) entries && (sample.check ((8,22),1909) entries && (sample.check ((8,23),1960) entries && (sample.check ((8,24),2004) entries && (sample.check ((8,25),2016) entries && (sample.check ((8,26),2018) entries && (sample.check ((8,27),1986) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N32
