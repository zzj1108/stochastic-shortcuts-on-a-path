import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private def cols2_0 : List Nat := columnHints% 32 5 20
private theorem check2_0 : sample.check ((5,20),1834) entries=true := by
  apply check_from_cache sample ((5,20),1834) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 32 5 21
private theorem check2_1 : sample.check ((5,21),1914) entries=true := by
  apply check_from_cache sample ((5,21),1914) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 32 5 22
private theorem check2_2 : sample.check ((5,22),1968) entries=true := by
  apply check_from_cache sample ((5,22),1968) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 32 5 23
private theorem check2_3 : sample.check ((5,23),2018) entries=true := by
  apply check_from_cache sample ((5,23),2018) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 32 5 24
private theorem check2_4 : sample.check ((5,24),2040) entries=true := by
  apply check_from_cache sample ((5,24),2040) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 32 5 25
private theorem check2_5 : sample.check ((5,25),2055) entries=true := by
  apply check_from_cache sample ((5,25),2055) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 32 5 26
private theorem check2_6 : sample.check ((5,26),2040) entries=true := by
  apply check_from_cache sample ((5,26),2040) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 32 5 27
private theorem check2_7 : sample.check ((5,27),2015) entries=true := by
  apply check_from_cache sample ((5,27),2015) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 32 5 28
private theorem check2_8 : sample.check ((5,28),1958) entries=true := by
  apply check_from_cache sample ((5,28),1958) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 32 5 29
private theorem check2_9 : sample.check ((5,29),1888) entries=true := by
  apply check_from_cache sample ((5,29),1888) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_10 : sample.check ((6,20),1831) entries=true := by decide +kernel
private def cols2_11 : List Nat := columnHints% 32 6 21
private theorem check2_11 : sample.check ((6,21),1904) entries=true := by
  apply check_from_cache sample ((6,21),1904) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,20),1834) entries && (sample.check ((5,21),1914) entries && (sample.check ((5,22),1968) entries && (sample.check ((5,23),2018) entries && (sample.check ((5,24),2040) entries && (sample.check ((5,25),2055) entries && (sample.check ((5,26),2040) entries && (sample.check ((5,27),2015) entries && (sample.check ((5,28),1958) entries && (sample.check ((5,29),1888) entries && (sample.check ((6,20),1831) entries && (sample.check ((6,21),1904) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N32
