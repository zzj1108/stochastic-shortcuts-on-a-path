import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols9_0 : List Nat := columnHints% 50 7 31
private theorem check9_0 : sample.check ((7,31),7148) entries=true := by
  apply check_from_cache sample ((7,31),7148) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 50 7 32
private theorem check9_1 : sample.check ((7,32),7328) entries=true := by
  apply check_from_cache sample ((7,32),7328) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 50 7 33
private theorem check9_2 : sample.check ((7,33),7506) entries=true := by
  apply check_from_cache sample ((7,33),7506) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 50 7 34
private theorem check9_3 : sample.check ((7,34),7644) entries=true := by
  apply check_from_cache sample ((7,34),7644) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 50 7 35
private theorem check9_4 : sample.check ((7,35),7777) entries=true := by
  apply check_from_cache sample ((7,35),7777) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 50 7 36
private theorem check9_5 : sample.check ((7,36),7868) entries=true := by
  apply check_from_cache sample ((7,36),7868) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 50 7 37
private theorem check9_6 : sample.check ((7,37),7951) entries=true := by
  apply check_from_cache sample ((7,37),7951) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 50 7 38
private theorem check9_7 : sample.check ((7,38),7990) entries=true := by
  apply check_from_cache sample ((7,38),7990) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 50 7 39
private theorem check9_8 : sample.check ((7,39),8018) entries=true := by
  apply check_from_cache sample ((7,39),8018) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 50 7 40
private theorem check9_9 : sample.check ((7,40),8000) entries=true := by
  apply check_from_cache sample ((7,40),8000) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 50 7 41
private theorem check9_10 : sample.check ((7,41),7968) entries=true := by
  apply check_from_cache sample ((7,41),7968) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 50 7 42
private theorem check9_11 : sample.check ((7,42),7888) entries=true := by
  apply check_from_cache sample ((7,42),7888) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,31),7148) entries && (sample.check ((7,32),7328) entries && (sample.check ((7,33),7506) entries && (sample.check ((7,34),7644) entries && (sample.check ((7,35),7777) entries && (sample.check ((7,36),7868) entries && (sample.check ((7,37),7951) entries && (sample.check ((7,38),7990) entries && (sample.check ((7,39),8018) entries && (sample.check ((7,40),8000) entries && (sample.check ((7,41),7968) entries && (sample.check ((7,42),7888) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N50
