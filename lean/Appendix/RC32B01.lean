import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private def cols1_0 : List Nat := columnHints% 32 3 27
private theorem check1_0 : sample.check ((3,27),1934) entries=true := by
  apply check_from_cache sample ((3,27),1934) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 32 3 28
private theorem check1_1 : sample.check ((3,28),1880) entries=true := by
  apply check_from_cache sample ((3,28),1880) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 32 4 20
private theorem check1_2 : sample.check ((4,20),1824) entries=true := by
  apply check_from_cache sample ((4,20),1824) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 32 4 21
private theorem check1_3 : sample.check ((4,21),1888) entries=true := by
  apply check_from_cache sample ((4,21),1888) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 32 4 22
private theorem check1_4 : sample.check ((4,22),1950) entries=true := by
  apply check_from_cache sample ((4,22),1950) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 32 4 23
private theorem check1_5 : sample.check ((4,23),1986) entries=true := by
  apply check_from_cache sample ((4,23),1986) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 32 4 24
private theorem check1_6 : sample.check ((4,24),2017) entries=true := by
  apply check_from_cache sample ((4,24),2017) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 32 4 25
private theorem check1_7 : sample.check ((4,25),2020) entries=true := by
  apply check_from_cache sample ((4,25),2020) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 32 4 26
private theorem check1_8 : sample.check ((4,26),2015) entries=true := by
  apply check_from_cache sample ((4,26),2015) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 32 4 27
private theorem check1_9 : sample.check ((4,27),1980) entries=true := by
  apply check_from_cache sample ((4,27),1980) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 32 4 28
private theorem check1_10 : sample.check ((4,28),1934) entries=true := by
  apply check_from_cache sample ((4,28),1934) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 32 4 29
private theorem check1_11 : sample.check ((4,29),1856) entries=true := by
  apply check_from_cache sample ((4,29),1856) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,27),1934) entries && (sample.check ((3,28),1880) entries && (sample.check ((4,20),1824) entries && (sample.check ((4,21),1888) entries && (sample.check ((4,22),1950) entries && (sample.check ((4,23),1986) entries && (sample.check ((4,24),2017) entries && (sample.check ((4,25),2020) entries && (sample.check ((4,26),2015) entries && (sample.check ((4,27),1980) entries && (sample.check ((4,28),1934) entries && (sample.check ((4,29),1856) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N32
