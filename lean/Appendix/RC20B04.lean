import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols4_0 : List Nat := columnHints% 20 2 18
private theorem check4_0 : sample.check ((2,18),426) entries=true := by
  apply check_from_cache sample ((2,18),426) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 20 2 19
private theorem check4_1 : sample.check ((2,19),384) entries=true := by
  apply check_from_cache sample ((2,19),384) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 20 3 5
private theorem check4_2 : sample.check ((3,5),60) entries=true := by
  apply check_from_cache sample ((3,5),60) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 20 3 6
private theorem check4_3 : sample.check ((3,6),112) entries=true := by
  apply check_from_cache sample ((3,6),112) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 20 3 7
private theorem check4_4 : sample.check ((3,7),173) entries=true := by
  apply check_from_cache sample ((3,7),173) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 20 3 8
private theorem check4_5 : sample.check ((3,8),224) entries=true := by
  apply check_from_cache sample ((3,8),224) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 20 3 9
private theorem check4_6 : sample.check ((3,9),281) entries=true := by
  apply check_from_cache sample ((3,9),281) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 20 3 10
private theorem check4_7 : sample.check ((3,10),326) entries=true := by
  apply check_from_cache sample ((3,10),326) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 20 3 11
private theorem check4_8 : sample.check ((3,11),374) entries=true := by
  apply check_from_cache sample ((3,11),374) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 20 3 12
private theorem check4_9 : sample.check ((3,12),408) entries=true := by
  apply check_from_cache sample ((3,12),408) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 20 3 13
private theorem check4_10 : sample.check ((3,13),442) entries=true := by
  apply check_from_cache sample ((3,13),442) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 20 3 14
private theorem check4_11 : sample.check ((3,14),460) entries=true := by
  apply check_from_cache sample ((3,14),460) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,18),426) entries && (sample.check ((2,19),384) entries && (sample.check ((3,5),60) entries && (sample.check ((3,6),112) entries && (sample.check ((3,7),173) entries && (sample.check ((3,8),224) entries && (sample.check ((3,9),281) entries && (sample.check ((3,10),326) entries && (sample.check ((3,11),374) entries && (sample.check ((3,12),408) entries && (sample.check ((3,13),442) entries && (sample.check ((3,14),460) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N20
