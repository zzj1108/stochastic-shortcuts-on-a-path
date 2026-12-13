import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols18_0 : List Nat := columnHints% 53 14 46
private theorem check18_0 : sample.check ((14,46),9220) entries=true := by
  apply check_from_cache sample ((14,46),9220) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 53 14 47
private theorem check18_1 : sample.check ((14,47),9040) entries=true := by
  apply check_from_cache sample ((14,47),9040) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 53 14 48
private theorem check18_2 : sample.check ((14,48),8835) entries=true := by
  apply check_from_cache sample ((14,48),8835) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 53 14 49
private theorem check18_3 : sample.check ((14,49),8568) entries=true := by
  apply check_from_cache sample ((14,49),8568) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_4 : sample.check ((14,50),8273) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((15,35),8430) entries=true := by decide +kernel
private def cols18_6 : List Nat := columnHints% 53 15 36
private theorem check18_6 : sample.check ((15,36),8650) entries=true := by
  apply check_from_cache sample ((15,36),8650) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 53 15 37
private theorem check18_7 : sample.check ((15,37),8861) entries=true := by
  apply check_from_cache sample ((15,37),8861) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 53 15 38
private theorem check18_8 : sample.check ((15,38),9020) entries=true := by
  apply check_from_cache sample ((15,38),9020) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 53 15 39
private theorem check18_9 : sample.check ((15,39),9167) entries=true := by
  apply check_from_cache sample ((15,39),9167) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 53 15 40
private theorem check18_10 : sample.check ((15,40),9260) entries=true := by
  apply check_from_cache sample ((15,40),9260) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 53 15 41
private theorem check18_11 : sample.check ((15,41),9338) entries=true := by
  apply check_from_cache sample ((15,41),9338) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,46),9220) entries && (sample.check ((14,47),9040) entries && (sample.check ((14,48),8835) entries && (sample.check ((14,49),8568) entries && (sample.check ((14,50),8273) entries && (sample.check ((15,35),8430) entries && (sample.check ((15,36),8650) entries && (sample.check ((15,37),8861) entries && (sample.check ((15,38),9020) entries && (sample.check ((15,39),9167) entries && (sample.check ((15,40),9260) entries && (sample.check ((15,41),9338) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N53
