import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols1_0 : List Nat := columnHints% 34 0 32
private theorem check1_0 : sample.check ((0,32),1752) entries=true := by
  apply check_from_cache sample ((0,32),1752) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 34 0 33
private theorem check1_1 : sample.check ((0,33),1632) entries=true := by
  apply check_from_cache sample ((0,33),1632) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 34 1 18
private theorem check1_2 : sample.check ((1,18),1632) entries=true := by
  apply check_from_cache sample ((1,18),1632) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 34 1 19
private theorem check1_3 : sample.check ((1,19),1738) entries=true := by
  apply check_from_cache sample ((1,19),1738) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 34 1 20
private theorem check1_4 : sample.check ((1,20),1824) entries=true := by
  apply check_from_cache sample ((1,20),1824) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 34 1 21
private theorem check1_5 : sample.check ((1,21),1913) entries=true := by
  apply check_from_cache sample ((1,21),1913) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 34 1 22
private theorem check1_6 : sample.check ((1,22),1980) entries=true := by
  apply check_from_cache sample ((1,22),1980) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 34 1 23
private theorem check1_7 : sample.check ((1,23),2047) entries=true := by
  apply check_from_cache sample ((1,23),2047) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 34 1 24
private theorem check1_8 : sample.check ((1,24),2090) entries=true := by
  apply check_from_cache sample ((1,24),2090) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 34 1 25
private theorem check1_9 : sample.check ((1,25),2130) entries=true := by
  apply check_from_cache sample ((1,25),2130) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 34 1 26
private theorem check1_10 : sample.check ((1,26),2144) entries=true := by
  apply check_from_cache sample ((1,26),2144) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 34 1 27
private theorem check1_11 : sample.check ((1,27),2152) entries=true := by
  apply check_from_cache sample ((1,27),2152) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,32),1752) entries && (sample.check ((0,33),1632) entries && (sample.check ((1,18),1632) entries && (sample.check ((1,19),1738) entries && (sample.check ((1,20),1824) entries && (sample.check ((1,21),1913) entries && (sample.check ((1,22),1980) entries && (sample.check ((1,23),2047) entries && (sample.check ((1,24),2090) entries && (sample.check ((1,25),2130) entries && (sample.check ((1,26),2144) entries && (sample.check ((1,27),2152) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N34
