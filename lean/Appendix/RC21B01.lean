import Appendix.RC21Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N21
open Cert
private def cols1_0 : List Nat := columnHints% 21 2 12
private theorem check1_0 : sample.check ((2,12),449) entries=true := by
  apply check_from_cache sample ((2,12),449) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 21 2 13
private theorem check1_1 : sample.check ((2,13),480) entries=true := by
  apply check_from_cache sample ((2,13),480) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 21 2 14
private theorem check1_2 : sample.check ((2,14),511) entries=true := by
  apply check_from_cache sample ((2,14),511) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 21 2 15
private theorem check1_3 : sample.check ((2,15),526) entries=true := by
  apply check_from_cache sample ((2,15),526) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 21 2 16
private theorem check1_4 : sample.check ((2,16),538) entries=true := by
  apply check_from_cache sample ((2,16),538) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 21 2 17
private theorem check1_5 : sample.check ((2,17),532) entries=true := by
  apply check_from_cache sample ((2,17),532) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 21 2 18
private theorem check1_6 : sample.check ((2,18),520) entries=true := by
  apply check_from_cache sample ((2,18),520) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 21 2 19
private theorem check1_7 : sample.check ((2,19),488) entries=true := by
  apply check_from_cache sample ((2,19),488) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 21 2 20
private theorem check1_8 : sample.check ((2,20),447) entries=true := by
  apply check_from_cache sample ((2,20),447) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 21 3 12
private theorem check1_9 : sample.check ((3,12),452) entries=true := by
  apply check_from_cache sample ((3,12),452) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 21 3 13
private theorem check1_10 : sample.check ((3,13),494) entries=true := by
  apply check_from_cache sample ((3,13),494) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 21 3 14
private theorem check1_11 : sample.check ((3,14),520) entries=true := by
  apply check_from_cache sample ((3,14),520) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,12),449) entries && (sample.check ((2,13),480) entries && (sample.check ((2,14),511) entries && (sample.check ((2,15),526) entries && (sample.check ((2,16),538) entries && (sample.check ((2,17),532) entries && (sample.check ((2,18),520) entries && (sample.check ((2,19),488) entries && (sample.check ((2,20),447) entries && (sample.check ((3,12),452) entries && (sample.check ((3,13),494) entries && (sample.check ((3,14),520) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N21
