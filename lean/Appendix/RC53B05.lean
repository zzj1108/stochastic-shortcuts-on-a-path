import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols5_0 : List Nat := columnHints% 53 6 38
private theorem check5_0 : sample.check ((6,38),9220) entries=true := by
  apply check_from_cache sample ((6,38),9220) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 53 6 39
private theorem check5_1 : sample.check ((6,39),9296) entries=true := by
  apply check_from_cache sample ((6,39),9296) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 53 6 40
private theorem check5_2 : sample.check ((6,40),9363) entries=true := by
  apply check_from_cache sample ((6,40),9363) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 53 6 41
private theorem check5_3 : sample.check ((6,41),9384) entries=true := by
  apply check_from_cache sample ((6,41),9384) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 53 6 42
private theorem check5_4 : sample.check ((6,42),9393) entries=true := by
  apply check_from_cache sample ((6,42),9393) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 53 6 43
private theorem check5_5 : sample.check ((6,43),9354) entries=true := by
  apply check_from_cache sample ((6,43),9354) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 53 6 44
private theorem check5_6 : sample.check ((6,44),9300) entries=true := by
  apply check_from_cache sample ((6,44),9300) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 53 6 45
private theorem check5_7 : sample.check ((6,45),9196) entries=true := by
  apply check_from_cache sample ((6,45),9196) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 53 6 46
private theorem check5_8 : sample.check ((6,46),9074) entries=true := by
  apply check_from_cache sample ((6,46),9074) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 53 6 47
private theorem check5_9 : sample.check ((6,47),8900) entries=true := by
  apply check_from_cache sample ((6,47),8900) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 53 6 48
private theorem check5_10 : sample.check ((6,48),8705) entries=true := by
  apply check_from_cache sample ((6,48),8705) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 53 6 49
private theorem check5_11 : sample.check ((6,49),8456) entries=true := by
  apply check_from_cache sample ((6,49),8456) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,38),9220) entries && (sample.check ((6,39),9296) entries && (sample.check ((6,40),9363) entries && (sample.check ((6,41),9384) entries && (sample.check ((6,42),9393) entries && (sample.check ((6,43),9354) entries && (sample.check ((6,44),9300) entries && (sample.check ((6,45),9196) entries && (sample.check ((6,46),9074) entries && (sample.check ((6,47),8900) entries && (sample.check ((6,48),8705) entries && (sample.check ((6,49),8456) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N53
