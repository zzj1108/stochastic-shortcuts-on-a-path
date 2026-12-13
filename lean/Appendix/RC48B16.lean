import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols16_0 : List Nat := columnHints% 48 14 33
private theorem check16_0 : sample.check ((14,33),6378) entries=true := by
  apply check_from_cache sample ((14,33),6378) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 48 14 34
private theorem check16_1 : sample.check ((14,34),6543) entries=true := by
  apply check_from_cache sample ((14,34),6543) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 48 14 35
private theorem check16_2 : sample.check ((14,35),6660) entries=true := by
  apply check_from_cache sample ((14,35),6660) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 48 14 36
private theorem check16_3 : sample.check ((14,36),6765) entries=true := by
  apply check_from_cache sample ((14,36),6765) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 48 14 37
private theorem check16_4 : sample.check ((14,37),6820) entries=true := by
  apply check_from_cache sample ((14,37),6820) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 48 14 38
private theorem check16_5 : sample.check ((14,38),6860) entries=true := by
  apply check_from_cache sample ((14,38),6860) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 48 14 39
private theorem check16_6 : sample.check ((14,39),6848) entries=true := by
  apply check_from_cache sample ((14,39),6848) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 48 14 40
private theorem check16_7 : sample.check ((14,40),6818) entries=true := by
  apply check_from_cache sample ((14,40),6818) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 48 14 41
private theorem check16_8 : sample.check ((14,41),6734) entries=true := by
  apply check_from_cache sample ((14,41),6734) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 48 14 42
private theorem check16_9 : sample.check ((14,42),6629) entries=true := by
  apply check_from_cache sample ((14,42),6629) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 48 14 43
private theorem check16_10 : sample.check ((14,43),6468) entries=true := by
  apply check_from_cache sample ((14,43),6468) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_11 : sample.check ((14,44),6283) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,33),6378) entries && (sample.check ((14,34),6543) entries && (sample.check ((14,35),6660) entries && (sample.check ((14,36),6765) entries && (sample.check ((14,37),6820) entries && (sample.check ((14,38),6860) entries && (sample.check ((14,39),6848) entries && (sample.check ((14,40),6818) entries && (sample.check ((14,41),6734) entries && (sample.check ((14,42),6629) entries && (sample.check ((14,43),6468) entries && (sample.check ((14,44),6283) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N48
