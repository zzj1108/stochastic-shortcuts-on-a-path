import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols16_0 : List Nat := columnHints% 58 12 43
private theorem check16_0 : sample.check ((12,43),12640) entries=true := by
  apply check_from_cache sample ((12,43),12640) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 58 12 44
private theorem check16_1 : sample.check ((12,44),12732) entries=true := by
  apply check_from_cache sample ((12,44),12732) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 58 12 45
private theorem check16_2 : sample.check ((12,45),12768) entries=true := by
  apply check_from_cache sample ((12,45),12768) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 58 12 46
private theorem check16_3 : sample.check ((12,46),12788) entries=true := by
  apply check_from_cache sample ((12,46),12788) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 58 12 47
private theorem check16_4 : sample.check ((12,47),12750) entries=true := by
  apply check_from_cache sample ((12,47),12750) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 58 12 48
private theorem check16_5 : sample.check ((12,48),12693) entries=true := by
  apply check_from_cache sample ((12,48),12693) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 58 12 49
private theorem check16_6 : sample.check ((12,49),12576) entries=true := by
  apply check_from_cache sample ((12,49),12576) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 58 12 50
private theorem check16_7 : sample.check ((12,50),12437) entries=true := by
  apply check_from_cache sample ((12,50),12437) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 58 12 51
private theorem check16_8 : sample.check ((12,51),12236) entries=true := by
  apply check_from_cache sample ((12,51),12236) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 58 12 52
private theorem check16_9 : sample.check ((12,52),12010) entries=true := by
  apply check_from_cache sample ((12,52),12010) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 58 12 53
private theorem check16_10 : sample.check ((12,53),11720) entries=true := by
  apply check_from_cache sample ((12,53),11720) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 58 12 54
private theorem check16_11 : sample.check ((12,54),11402) entries=true := by
  apply check_from_cache sample ((12,54),11402) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,43),12640) entries && (sample.check ((12,44),12732) entries && (sample.check ((12,45),12768) entries && (sample.check ((12,46),12788) entries && (sample.check ((12,47),12750) entries && (sample.check ((12,48),12693) entries && (sample.check ((12,49),12576) entries && (sample.check ((12,50),12437) entries && (sample.check ((12,51),12236) entries && (sample.check ((12,52),12010) entries && (sample.check ((12,53),11720) entries && (sample.check ((12,54),11402) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N58
