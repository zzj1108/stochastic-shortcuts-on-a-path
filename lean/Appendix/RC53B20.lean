import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols20_0 : List Nat := columnHints% 53 16 39
private theorem check20_0 : sample.check ((16,39),8976) entries=true := by
  apply check_from_cache sample ((16,39),8976) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 53 16 40
private theorem check20_1 : sample.check ((16,40),9098) entries=true := by
  apply check_from_cache sample ((16,40),9098) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 53 16 41
private theorem check20_2 : sample.check ((16,41),9164) entries=true := by
  apply check_from_cache sample ((16,41),9164) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 53 16 42
private theorem check20_3 : sample.check ((16,42),9213) entries=true := by
  apply check_from_cache sample ((16,42),9213) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 53 16 43
private theorem check20_4 : sample.check ((16,43),9204) entries=true := by
  apply check_from_cache sample ((16,43),9204) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_5 : List Nat := columnHints% 53 16 44
private theorem check20_5 : sample.check ((16,44),9175) entries=true := by
  apply check_from_cache sample ((16,44),9175) cols20_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_6 : List Nat := columnHints% 53 16 45
private theorem check20_6 : sample.check ((16,45),9086) entries=true := by
  apply check_from_cache sample ((16,45),9086) cols20_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_7 : List Nat := columnHints% 53 16 46
private theorem check20_7 : sample.check ((16,46),8974) entries=true := by
  apply check_from_cache sample ((16,46),8974) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_8 : sample.check ((16,47),8800) entries=true := by decide +kernel
private theorem check20_9 : sample.check ((16,48),8600) entries=true := by decide +kernel
private theorem check20_10 : sample.check ((16,49),8336) entries=true := by decide +kernel
private theorem check20_11 : sample.check ((17,36),8196) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,39),8976) entries && (sample.check ((16,40),9098) entries && (sample.check ((16,41),9164) entries && (sample.check ((16,42),9213) entries && (sample.check ((16,43),9204) entries && (sample.check ((16,44),9175) entries && (sample.check ((16,45),9086) entries && (sample.check ((16,46),8974) entries && (sample.check ((16,47),8800) entries && (sample.check ((16,48),8600) entries && (sample.check ((16,49),8336) entries && (sample.check ((17,36),8196) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N53
