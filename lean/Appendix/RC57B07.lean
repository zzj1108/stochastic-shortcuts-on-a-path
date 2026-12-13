import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols7_0 : List Nat := columnHints% 57 8 36
private theorem check7_0 : sample.check ((8,36),10823) entries=true := by
  apply check_from_cache sample ((8,36),10823) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 57 8 37
private theorem check7_1 : sample.check ((8,37),11046) entries=true := by
  apply check_from_cache sample ((8,37),11046) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 57 8 38
private theorem check7_2 : sample.check ((8,38),11266) entries=true := by
  apply check_from_cache sample ((8,38),11266) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 57 8 39
private theorem check7_3 : sample.check ((8,39),11440) entries=true := by
  apply check_from_cache sample ((8,39),11440) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 57 8 40
private theorem check7_4 : sample.check ((8,40),11608) entries=true := by
  apply check_from_cache sample ((8,40),11608) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 57 8 41
private theorem check7_5 : sample.check ((8,41),11728) entries=true := by
  apply check_from_cache sample ((8,41),11728) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 57 8 42
private theorem check7_6 : sample.check ((8,42),11839) entries=true := by
  apply check_from_cache sample ((8,42),11839) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 57 8 43
private theorem check7_7 : sample.check ((8,43),11900) entries=true := by
  apply check_from_cache sample ((8,43),11900) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 57 8 44
private theorem check7_8 : sample.check ((8,44),11949) entries=true := by
  apply check_from_cache sample ((8,44),11949) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 57 8 45
private theorem check7_9 : sample.check ((8,45),11946) entries=true := by
  apply check_from_cache sample ((8,45),11946) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 57 8 46
private theorem check7_10 : sample.check ((8,46),11928) entries=true := by
  apply check_from_cache sample ((8,46),11928) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 57 8 47
private theorem check7_11 : sample.check ((8,47),11856) entries=true := by
  apply check_from_cache sample ((8,47),11856) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,36),10823) entries && (sample.check ((8,37),11046) entries && (sample.check ((8,38),11266) entries && (sample.check ((8,39),11440) entries && (sample.check ((8,40),11608) entries && (sample.check ((8,41),11728) entries && (sample.check ((8,42),11839) entries && (sample.check ((8,43),11900) entries && (sample.check ((8,44),11949) entries && (sample.check ((8,45),11946) entries && (sample.check ((8,46),11928) entries && (sample.check ((8,47),11856) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N57
