import Appendix.RC18Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
private def cols3_0 : List Nat := columnHints% 18 4 16
private theorem check3_0 : sample.check ((4,16),315) entries=true := by
  apply check_from_cache sample ((4,16),315) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 18 4 17
private theorem check3_1 : sample.check ((4,17),280) entries=true := by
  apply check_from_cache sample ((4,17),280) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_2 : sample.check ((5,11),263) entries=true := by decide +kernel
private def cols3_3 : List Nat := columnHints% 18 5 12
private theorem check3_3 : sample.check ((5,12),290) entries=true := by
  apply check_from_cache sample ((5,12),290) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 18 5 13
private theorem check3_4 : sample.check ((5,13),314) entries=true := by
  apply check_from_cache sample ((5,13),314) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 18 5 14
private theorem check3_5 : sample.check ((5,14),320) entries=true := by
  apply check_from_cache sample ((5,14),320) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 18 5 15
private theorem check3_6 : sample.check ((5,15),320) entries=true := by
  apply check_from_cache sample ((5,15),320) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 18 5 16
private theorem check3_7 : sample.check ((5,16),300) entries=true := by
  apply check_from_cache sample ((5,16),300) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_8 : sample.check ((5,17),271) entries=true := by decide +kernel
private theorem check3_9 : sample.check ((6,12),263) entries=true := by decide +kernel
private def cols3_10 : List Nat := columnHints% 18 6 13
private theorem check3_10 : sample.check ((6,13),284) entries=true := by
  apply check_from_cache sample ((6,13),284) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 18 6 14
private theorem check3_11 : sample.check ((6,14),300) entries=true := by
  apply check_from_cache sample ((6,14),300) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,16),315) entries && (sample.check ((4,17),280) entries && (sample.check ((5,11),263) entries && (sample.check ((5,12),290) entries && (sample.check ((5,13),314) entries && (sample.check ((5,14),320) entries && (sample.check ((5,15),320) entries && (sample.check ((5,16),300) entries && (sample.check ((5,17),271) entries && (sample.check ((6,12),263) entries && (sample.check ((6,13),284) entries && (sample.check ((6,14),300) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N18
