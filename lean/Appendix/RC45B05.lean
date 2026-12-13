import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols5_0 : List Nat := columnHints% 45 7 33
private theorem check5_0 : sample.check ((7,33),5786) entries=true := by
  apply check_from_cache sample ((7,33),5786) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 45 7 34
private theorem check5_1 : sample.check ((7,34),5824) entries=true := by
  apply check_from_cache sample ((7,34),5824) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 45 7 35
private theorem check5_2 : sample.check ((7,35),5852) entries=true := by
  apply check_from_cache sample ((7,35),5852) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 45 7 36
private theorem check5_3 : sample.check ((7,36),5838) entries=true := by
  apply check_from_cache sample ((7,36),5838) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 45 7 37
private theorem check5_4 : sample.check ((7,37),5811) entries=true := by
  apply check_from_cache sample ((7,37),5811) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 45 7 38
private theorem check5_5 : sample.check ((7,38),5740) entries=true := by
  apply check_from_cache sample ((7,38),5740) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 45 7 39
private theorem check5_6 : sample.check ((7,39),5653) entries=true := by
  apply check_from_cache sample ((7,39),5653) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 45 7 40
private theorem check5_7 : sample.check ((7,40),5520) entries=true := by
  apply check_from_cache sample ((7,40),5520) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 45 7 41
private theorem check5_8 : sample.check ((7,41),5368) entries=true := by
  apply check_from_cache sample ((7,41),5368) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 45 7 42
private theorem check5_9 : sample.check ((7,42),5168) entries=true := by
  apply check_from_cache sample ((7,42),5168) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 45 8 28
private theorem check5_10 : sample.check ((8,28),5217) entries=true := by
  apply check_from_cache sample ((8,28),5217) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 45 8 29
private theorem check5_11 : sample.check ((8,29),5370) entries=true := by
  apply check_from_cache sample ((8,29),5370) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,33),5786) entries && (sample.check ((7,34),5824) entries && (sample.check ((7,35),5852) entries && (sample.check ((7,36),5838) entries && (sample.check ((7,37),5811) entries && (sample.check ((7,38),5740) entries && (sample.check ((7,39),5653) entries && (sample.check ((7,40),5520) entries && (sample.check ((7,41),5368) entries && (sample.check ((7,42),5168) entries && (sample.check ((8,28),5217) entries && (sample.check ((8,29),5370) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N45
