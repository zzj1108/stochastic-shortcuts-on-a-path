import Appendix.RC22Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private def cols4_0 : List Nat := columnHints% 22 5 16
private theorem check4_0 : sample.check ((5,16),620) entries=true := by
  apply check_from_cache sample ((5,16),620) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 22 5 17
private theorem check4_1 : sample.check ((5,17),635) entries=true := by
  apply check_from_cache sample ((5,17),635) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 22 5 18
private theorem check4_2 : sample.check ((5,18),628) entries=true := by
  apply check_from_cache sample ((5,18),628) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 22 5 19
private theorem check4_3 : sample.check ((5,19),613) entries=true := by
  apply check_from_cache sample ((5,19),613) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 22 5 20
private theorem check4_4 : sample.check ((5,20),574) entries=true := by
  apply check_from_cache sample ((5,20),574) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 22 5 21
private theorem check4_5 : sample.check ((5,21),524) entries=true := by
  apply check_from_cache sample ((5,21),524) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 22 6 14
private theorem check4_6 : sample.check ((6,14),532) entries=true := by
  apply check_from_cache sample ((6,14),532) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 22 6 15
private theorem check4_7 : sample.check ((6,15),568) entries=true := by
  apply check_from_cache sample ((6,15),568) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 22 6 16
private theorem check4_8 : sample.check ((6,16),600) entries=true := by
  apply check_from_cache sample ((6,16),600) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 22 6 17
private theorem check4_9 : sample.check ((6,17),610) entries=true := by
  apply check_from_cache sample ((6,17),610) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 22 6 18
private theorem check4_10 : sample.check ((6,18),613) entries=true := by
  apply check_from_cache sample ((6,18),613) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 22 6 19
private theorem check4_11 : sample.check ((6,19),592) entries=true := by
  apply check_from_cache sample ((6,19),592) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,16),620) entries && (sample.check ((5,17),635) entries && (sample.check ((5,18),628) entries && (sample.check ((5,19),613) entries && (sample.check ((5,20),574) entries && (sample.check ((5,21),524) entries && (sample.check ((6,14),532) entries && (sample.check ((6,15),568) entries && (sample.check ((6,16),600) entries && (sample.check ((6,17),610) entries && (sample.check ((6,18),613) entries && (sample.check ((6,19),592) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N22
