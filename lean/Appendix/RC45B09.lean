import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols9_0 : List Nat := columnHints% 45 10 37
private theorem check9_0 : sample.check ((10,37),5824) entries=true := by
  apply check_from_cache sample ((10,37),5824) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 45 10 38
private theorem check9_1 : sample.check ((10,38),5771) entries=true := by
  apply check_from_cache sample ((10,38),5771) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 45 10 39
private theorem check9_2 : sample.check ((10,39),5670) entries=true := by
  apply check_from_cache sample ((10,39),5670) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 45 10 40
private theorem check9_3 : sample.check ((10,40),5550) entries=true := by
  apply check_from_cache sample ((10,40),5550) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 45 10 41
private theorem check9_4 : sample.check ((10,41),5380) entries=true := by
  apply check_from_cache sample ((10,41),5380) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_5 : sample.check ((10,42),5188) entries=true := by decide +kernel
private theorem check9_6 : sample.check ((11,29),5196) entries=true := by decide +kernel
private def cols9_7 : List Nat := columnHints% 45 11 30
private theorem check9_7 : sample.check ((11,30),5352) entries=true := by
  apply check_from_cache sample ((11,30),5352) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 45 11 31
private theorem check9_8 : sample.check ((11,31),5502) entries=true := by
  apply check_from_cache sample ((11,31),5502) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 45 11 32
private theorem check9_9 : sample.check ((11,32),5610) entries=true := by
  apply check_from_cache sample ((11,32),5610) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 45 11 33
private theorem check9_10 : sample.check ((11,33),5709) entries=true := by
  apply check_from_cache sample ((11,33),5709) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 45 11 34
private theorem check9_11 : sample.check ((11,34),5764) entries=true := by
  apply check_from_cache sample ((11,34),5764) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,37),5824) entries && (sample.check ((10,38),5771) entries && (sample.check ((10,39),5670) entries && (sample.check ((10,40),5550) entries && (sample.check ((10,41),5380) entries && (sample.check ((10,42),5188) entries && (sample.check ((11,29),5196) entries && (sample.check ((11,30),5352) entries && (sample.check ((11,31),5502) entries && (sample.check ((11,32),5610) entries && (sample.check ((11,33),5709) entries && (sample.check ((11,34),5764) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N45
