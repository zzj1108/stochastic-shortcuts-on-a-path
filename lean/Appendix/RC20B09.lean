import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols9_0 : List Nat := columnHints% 20 7 13
private theorem check9_0 : sample.check ((7,13),341) entries=true := by
  apply check_from_cache sample ((7,13),341) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 20 7 14
private theorem check9_1 : sample.check ((7,14),374) entries=true := by
  apply check_from_cache sample ((7,14),374) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 20 7 15
private theorem check9_2 : sample.check ((7,15),402) entries=true := by
  apply check_from_cache sample ((7,15),402) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 20 7 16
private theorem check9_3 : sample.check ((7,16),408) entries=true := by
  apply check_from_cache sample ((7,16),408) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 20 7 17
private theorem check9_4 : sample.check ((7,17),406) entries=true := by
  apply check_from_cache sample ((7,17),406) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 20 7 18
private theorem check9_5 : sample.check ((7,18),380) entries=true := by
  apply check_from_cache sample ((7,18),380) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 20 7 19
private theorem check9_6 : sample.check ((7,19),343) entries=true := by
  apply check_from_cache sample ((7,19),343) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_7 : sample.check ((8,10),90) entries=true := by decide +kernel
private def cols9_8 : List Nat := columnHints% 20 8 11
private theorem check9_8 : sample.check ((8,11),162) entries=true := by
  apply check_from_cache sample ((8,11),162) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 20 8 12
private theorem check9_9 : sample.check ((8,12),233) entries=true := by
  apply check_from_cache sample ((8,12),233) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 20 8 13
private theorem check9_10 : sample.check ((8,13),284) entries=true := by
  apply check_from_cache sample ((8,13),284) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 20 8 14
private theorem check9_11 : sample.check ((8,14),331) entries=true := by
  apply check_from_cache sample ((8,14),331) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,13),341) entries && (sample.check ((7,14),374) entries && (sample.check ((7,15),402) entries && (sample.check ((7,16),408) entries && (sample.check ((7,17),406) entries && (sample.check ((7,18),380) entries && (sample.check ((7,19),343) entries && (sample.check ((8,10),90) entries && (sample.check ((8,11),162) entries && (sample.check ((8,12),233) entries && (sample.check ((8,13),284) entries && (sample.check ((8,14),331) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N20
