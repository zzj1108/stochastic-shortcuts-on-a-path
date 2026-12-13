import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols12_0 : List Nat := columnHints% 58 10 37
private theorem check12_0 : sample.check ((10,37),11570) entries=true := by
  apply check_from_cache sample ((10,37),11570) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 58 10 38
private theorem check12_1 : sample.check ((10,38),11829) entries=true := by
  apply check_from_cache sample ((10,38),11829) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 58 10 39
private theorem check12_2 : sample.check ((10,39),12040) entries=true := by
  apply check_from_cache sample ((10,39),12040) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 58 10 40
private theorem check12_3 : sample.check ((10,40),12245) entries=true := by
  apply check_from_cache sample ((10,40),12245) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 58 10 41
private theorem check12_4 : sample.check ((10,41),12400) entries=true := by
  apply check_from_cache sample ((10,41),12400) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 58 10 42
private theorem check12_5 : sample.check ((10,42),12546) entries=true := by
  apply check_from_cache sample ((10,42),12546) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 58 10 43
private theorem check12_6 : sample.check ((10,43),12640) entries=true := by
  apply check_from_cache sample ((10,43),12640) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 58 10 44
private theorem check12_7 : sample.check ((10,44),12722) entries=true := by
  apply check_from_cache sample ((10,44),12722) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 58 10 45
private theorem check12_8 : sample.check ((10,45),12750) entries=true := by
  apply check_from_cache sample ((10,45),12750) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 58 10 46
private theorem check12_9 : sample.check ((10,46),12763) entries=true := by
  apply check_from_cache sample ((10,46),12763) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 58 10 47
private theorem check12_10 : sample.check ((10,47),12720) entries=true := by
  apply check_from_cache sample ((10,47),12720) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 58 10 48
private theorem check12_11 : sample.check ((10,48),12659) entries=true := by
  apply check_from_cache sample ((10,48),12659) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,37),11570) entries && (sample.check ((10,38),11829) entries && (sample.check ((10,39),12040) entries && (sample.check ((10,40),12245) entries && (sample.check ((10,41),12400) entries && (sample.check ((10,42),12546) entries && (sample.check ((10,43),12640) entries && (sample.check ((10,44),12722) entries && (sample.check ((10,45),12750) entries && (sample.check ((10,46),12763) entries && (sample.check ((10,47),12720) entries && (sample.check ((10,48),12659) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N58
