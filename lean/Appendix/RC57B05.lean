import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols5_0 : List Nat := columnHints% 57 6 50
private theorem check5_0 : sample.check ((6,50),11151) entries=true := by
  apply check_from_cache sample ((6,50),11151) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 57 6 51
private theorem check5_1 : sample.check ((6,51),10934) entries=true := by
  apply check_from_cache sample ((6,51),10934) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 57 6 52
private theorem check5_2 : sample.check ((6,52),10694) entries=true := by
  apply check_from_cache sample ((6,52),10694) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 57 6 53
private theorem check5_3 : sample.check ((6,53),10396) entries=true := by
  apply check_from_cache sample ((6,53),10396) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 57 7 35
private theorem check5_4 : sample.check ((7,35),10472) entries=true := by
  apply check_from_cache sample ((7,35),10472) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 57 7 36
private theorem check5_5 : sample.check ((7,36),10710) entries=true := by
  apply check_from_cache sample ((7,36),10710) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 57 7 37
private theorem check5_6 : sample.check ((7,37),10947) entries=true := by
  apply check_from_cache sample ((7,37),10947) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 57 7 38
private theorem check5_7 : sample.check ((7,38),11140) entries=true := by
  apply check_from_cache sample ((7,38),11140) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 57 7 39
private theorem check5_8 : sample.check ((7,39),11329) entries=true := by
  apply check_from_cache sample ((7,39),11329) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 57 7 40
private theorem check5_9 : sample.check ((7,40),11472) entries=true := by
  apply check_from_cache sample ((7,40),11472) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 57 7 41
private theorem check5_10 : sample.check ((7,41),11608) entries=true := by
  apply check_from_cache sample ((7,41),11608) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 57 7 42
private theorem check5_11 : sample.check ((7,42),11696) entries=true := by
  apply check_from_cache sample ((7,42),11696) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,50),11151) entries && (sample.check ((6,51),10934) entries && (sample.check ((6,52),10694) entries && (sample.check ((6,53),10396) entries && (sample.check ((7,35),10472) entries && (sample.check ((7,36),10710) entries && (sample.check ((7,37),10947) entries && (sample.check ((7,38),11140) entries && (sample.check ((7,39),11329) entries && (sample.check ((7,40),11472) entries && (sample.check ((7,41),11608) entries && (sample.check ((7,42),11696) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N57
