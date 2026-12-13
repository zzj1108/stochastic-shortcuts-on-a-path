import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols17_0 : List Nat := columnHints% 49 13 44
private theorem check17_0 : sample.check ((13,44),7000) entries=true := by
  apply check_from_cache sample ((13,44),7000) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 49 13 45
private theorem check17_1 : sample.check ((13,45),6801) entries=true := by
  apply check_from_cache sample ((13,45),6801) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_2 : sample.check ((13,46),6544) entries=true := by decide +kernel
private theorem check17_3 : sample.check ((14,32),6523) entries=true := by decide +kernel
private def cols17_4 : List Nat := columnHints% 49 14 33
private theorem check17_4 : sample.check ((14,33),6720) entries=true := by
  apply check_from_cache sample ((14,33),6720) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 49 14 34
private theorem check17_5 : sample.check ((14,34),6909) entries=true := by
  apply check_from_cache sample ((14,34),6909) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 49 14 35
private theorem check17_6 : sample.check ((14,35),7050) entries=true := by
  apply check_from_cache sample ((14,35),7050) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 49 14 36
private theorem check17_7 : sample.check ((14,36),7180) entries=true := by
  apply check_from_cache sample ((14,36),7180) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 49 14 37
private theorem check17_8 : sample.check ((14,37),7260) entries=true := by
  apply check_from_cache sample ((14,37),7260) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 49 14 38
private theorem check17_9 : sample.check ((14,38),7326) entries=true := by
  apply check_from_cache sample ((14,38),7326) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 49 14 39
private theorem check17_10 : sample.check ((14,39),7340) entries=true := by
  apply check_from_cache sample ((14,39),7340) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 49 14 40
private theorem check17_11 : sample.check ((14,40),7337) entries=true := by
  apply check_from_cache sample ((14,40),7337) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,44),7000) entries && (sample.check ((13,45),6801) entries && (sample.check ((13,46),6544) entries && (sample.check ((14,32),6523) entries && (sample.check ((14,33),6720) entries && (sample.check ((14,34),6909) entries && (sample.check ((14,35),7050) entries && (sample.check ((14,36),7180) entries && (sample.check ((14,37),7260) entries && (sample.check ((14,38),7326) entries && (sample.check ((14,39),7340) entries && (sample.check ((14,40),7337) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N49
