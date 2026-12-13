import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols6_0 : List Nat := columnHints% 58 6 48
private theorem check6_0 : sample.check ((6,48),12140) entries=true := by
  apply check_from_cache sample ((6,48),12140) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 58 6 49
private theorem check6_1 : sample.check ((6,49),12026) entries=true := by
  apply check_from_cache sample ((6,49),12026) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 58 6 50
private theorem check6_2 : sample.check ((6,50),11893) entries=true := by
  apply check_from_cache sample ((6,50),11893) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 58 6 51
private theorem check6_3 : sample.check ((6,51),11704) entries=true := by
  apply check_from_cache sample ((6,51),11704) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 58 6 52
private theorem check6_4 : sample.check ((6,52),11493) entries=true := by
  apply check_from_cache sample ((6,52),11493) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 58 6 53
private theorem check6_5 : sample.check ((6,53),11224) entries=true := by
  apply check_from_cache sample ((6,53),11224) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 58 6 54
private theorem check6_6 : sample.check ((6,54),10930) entries=true := by
  apply check_from_cache sample ((6,54),10930) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 58 7 35
private theorem check6_7 : sample.check ((7,35),10857) entries=true := by
  apply check_from_cache sample ((7,35),10857) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 58 7 36
private theorem check6_8 : sample.check ((7,36),11116) entries=true := by
  apply check_from_cache sample ((7,36),11116) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 58 7 37
private theorem check6_9 : sample.check ((7,37),11375) entries=true := by
  apply check_from_cache sample ((7,37),11375) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 58 7 38
private theorem check6_10 : sample.check ((7,38),11590) entries=true := by
  apply check_from_cache sample ((7,38),11590) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 58 7 39
private theorem check6_11 : sample.check ((7,39),11802) entries=true := by
  apply check_from_cache sample ((7,39),11802) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,48),12140) entries && (sample.check ((6,49),12026) entries && (sample.check ((6,50),11893) entries && (sample.check ((6,51),11704) entries && (sample.check ((6,52),11493) entries && (sample.check ((6,53),11224) entries && (sample.check ((6,54),10930) entries && (sample.check ((7,35),10857) entries && (sample.check ((7,36),11116) entries && (sample.check ((7,37),11375) entries && (sample.check ((7,38),11590) entries && (sample.check ((7,39),11802) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N58
