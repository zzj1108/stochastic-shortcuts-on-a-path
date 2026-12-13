import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols9_0 : List Nat := columnHints% 26 7 23
private theorem check9_0 : sample.check ((7,23),990) entries=true := by
  apply check_from_cache sample ((7,23),990) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 26 7 24
private theorem check9_1 : sample.check ((7,24),928) entries=true := by
  apply check_from_cache sample ((7,24),928) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 26 7 25
private theorem check9_2 : sample.check ((7,25),852) entries=true := by
  apply check_from_cache sample ((7,25),852) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_3 : sample.check ((8,14),625) entries=true := by decide +kernel
private def cols9_4 : List Nat := columnHints% 26 8 15
private theorem check9_4 : sample.check ((8,15),716) entries=true := by
  apply check_from_cache sample ((8,15),716) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 26 8 16
private theorem check9_5 : sample.check ((8,16),806) entries=true := by
  apply check_from_cache sample ((8,16),806) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 26 8 17
private theorem check9_6 : sample.check ((8,17),872) entries=true := by
  apply check_from_cache sample ((8,17),872) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 26 8 18
private theorem check9_7 : sample.check ((8,18),934) entries=true := by
  apply check_from_cache sample ((8,18),934) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 26 8 19
private theorem check9_8 : sample.check ((8,19),970) entries=true := by
  apply check_from_cache sample ((8,19),970) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 26 8 20
private theorem check9_9 : sample.check ((8,20),999) entries=true := by
  apply check_from_cache sample ((8,20),999) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 26 8 21
private theorem check9_10 : sample.check ((8,21),1000) entries=true := by
  apply check_from_cache sample ((8,21),1000) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 26 8 22
private theorem check9_11 : sample.check ((8,22),991) entries=true := by
  apply check_from_cache sample ((8,22),991) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,23),990) entries && (sample.check ((7,24),928) entries && (sample.check ((7,25),852) entries && (sample.check ((8,14),625) entries && (sample.check ((8,15),716) entries && (sample.check ((8,16),806) entries && (sample.check ((8,17),872) entries && (sample.check ((8,18),934) entries && (sample.check ((8,19),970) entries && (sample.check ((8,20),999) entries && (sample.check ((8,21),1000) entries && (sample.check ((8,22),991) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N26
