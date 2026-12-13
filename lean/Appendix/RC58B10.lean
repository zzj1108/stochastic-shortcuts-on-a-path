import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols10_0 : List Nat := columnHints% 58 8 55
private theorem check10_0 : sample.check ((8,55),10856) entries=true := by
  apply check_from_cache sample ((8,55),10856) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 58 9 35
private theorem check10_1 : sample.check ((9,35),11008) entries=true := by
  apply check_from_cache sample ((9,35),11008) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 58 9 36
private theorem check10_2 : sample.check ((9,36),11284) entries=true := by
  apply check_from_cache sample ((9,36),11284) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 58 9 37
private theorem check10_3 : sample.check ((9,37),11559) entries=true := by
  apply check_from_cache sample ((9,37),11559) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 58 9 38
private theorem check10_4 : sample.check ((9,38),11788) entries=true := by
  apply check_from_cache sample ((9,38),11788) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 58 9 39
private theorem check10_5 : sample.check ((9,39),12013) entries=true := by
  apply check_from_cache sample ((9,39),12013) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 58 9 40
private theorem check10_6 : sample.check ((9,40),12190) entries=true := by
  apply check_from_cache sample ((9,40),12190) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 58 9 41
private theorem check10_7 : sample.check ((9,41),12360) entries=true := by
  apply check_from_cache sample ((9,41),12360) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 58 9 42
private theorem check10_8 : sample.check ((9,42),12480) entries=true := by
  apply check_from_cache sample ((9,42),12480) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 58 9 43
private theorem check10_9 : sample.check ((9,43),12590) entries=true := by
  apply check_from_cache sample ((9,43),12590) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 58 9 44
private theorem check10_10 : sample.check ((9,44),12648) entries=true := by
  apply check_from_cache sample ((9,44),12648) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 58 9 45
private theorem check10_11 : sample.check ((9,45),12693) entries=true := by
  apply check_from_cache sample ((9,45),12693) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,55),10856) entries && (sample.check ((9,35),11008) entries && (sample.check ((9,36),11284) entries && (sample.check ((9,37),11559) entries && (sample.check ((9,38),11788) entries && (sample.check ((9,39),12013) entries && (sample.check ((9,40),12190) entries && (sample.check ((9,41),12360) entries && (sample.check ((9,42),12480) entries && (sample.check ((9,43),12590) entries && (sample.check ((9,44),12648) entries && (sample.check ((9,45),12693) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N58
