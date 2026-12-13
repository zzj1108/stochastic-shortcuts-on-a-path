import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols2_0 : List Nat := columnHints% 24 1 20
private theorem check2_0 : sample.check ((1,20),744) entries=true := by
  apply check_from_cache sample ((1,20),744) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 24 1 21
private theorem check2_1 : sample.check ((1,21),723) entries=true := by
  apply check_from_cache sample ((1,21),723) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 24 1 22
private theorem check2_2 : sample.check ((1,22),680) entries=true := by
  apply check_from_cache sample ((1,22),680) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 24 1 23
private theorem check2_3 : sample.check ((1,23),627) entries=true := by
  apply check_from_cache sample ((1,23),627) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 24 2 9
private theorem check2_4 : sample.check ((2,9),380) entries=true := by
  apply check_from_cache sample ((2,9),380) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 24 2 10
private theorem check2_5 : sample.check ((2,10),452) entries=true := by
  apply check_from_cache sample ((2,10),452) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 24 2 11
private theorem check2_6 : sample.check ((2,11),512) entries=true := by
  apply check_from_cache sample ((2,11),512) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 24 2 12
private theorem check2_7 : sample.check ((2,12),578) entries=true := by
  apply check_from_cache sample ((2,12),578) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 24 2 13
private theorem check2_8 : sample.check ((2,13),630) entries=true := by
  apply check_from_cache sample ((2,13),630) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 24 2 14
private theorem check2_9 : sample.check ((2,14),685) entries=true := by
  apply check_from_cache sample ((2,14),685) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 24 2 15
private theorem check2_10 : sample.check ((2,15),724) entries=true := by
  apply check_from_cache sample ((2,15),724) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 24 2 16
private theorem check2_11 : sample.check ((2,16),763) entries=true := by
  apply check_from_cache sample ((2,16),763) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,20),744) entries && (sample.check ((1,21),723) entries && (sample.check ((1,22),680) entries && (sample.check ((1,23),627) entries && (sample.check ((2,9),380) entries && (sample.check ((2,10),452) entries && (sample.check ((2,11),512) entries && (sample.check ((2,12),578) entries && (sample.check ((2,13),630) entries && (sample.check ((2,14),685) entries && (sample.check ((2,15),724) entries && (sample.check ((2,16),763) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N24
