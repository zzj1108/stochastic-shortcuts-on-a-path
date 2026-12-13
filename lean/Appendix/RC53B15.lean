import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols15_0 : List Nat := columnHints% 53 12 45
private theorem check15_0 : sample.check ((12,45),9488) entries=true := by
  apply check_from_cache sample ((12,45),9488) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 53 12 46
private theorem check15_1 : sample.check ((12,46),9363) entries=true := by
  apply check_from_cache sample ((12,46),9363) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 53 12 47
private theorem check15_2 : sample.check ((12,47),9180) entries=true := by
  apply check_from_cache sample ((12,47),9180) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 53 12 48
private theorem check15_3 : sample.check ((12,48),8973) entries=true := by
  apply check_from_cache sample ((12,48),8973) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 53 12 49
private theorem check15_4 : sample.check ((12,49),8706) entries=true := by
  apply check_from_cache sample ((12,49),8706) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 53 12 50
private theorem check15_5 : sample.check ((12,50),8412) entries=true := by
  apply check_from_cache sample ((12,50),8412) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_6 : sample.check ((13,33),8278) entries=true := by decide +kernel
private def cols15_7 : List Nat := columnHints% 53 13 34
private theorem check15_7 : sample.check ((13,34),8530) entries=true := by
  apply check_from_cache sample ((13,34),8530) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 53 13 35
private theorem check15_8 : sample.check ((13,35),8777) entries=true := by
  apply check_from_cache sample ((13,35),8777) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 53 13 36
private theorem check15_9 : sample.check ((13,36),8976) entries=true := by
  apply check_from_cache sample ((13,36),8976) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 53 13 37
private theorem check15_10 : sample.check ((13,37),9167) entries=true := by
  apply check_from_cache sample ((13,37),9167) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 53 13 38
private theorem check15_11 : sample.check ((13,38),9308) entries=true := by
  apply check_from_cache sample ((13,38),9308) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,45),9488) entries && (sample.check ((12,46),9363) entries && (sample.check ((12,47),9180) entries && (sample.check ((12,48),8973) entries && (sample.check ((12,49),8706) entries && (sample.check ((12,50),8412) entries && (sample.check ((13,33),8278) entries && (sample.check ((13,34),8530) entries && (sample.check ((13,35),8777) entries && (sample.check ((13,36),8976) entries && (sample.check ((13,37),9167) entries && (sample.check ((13,38),9308) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N53
