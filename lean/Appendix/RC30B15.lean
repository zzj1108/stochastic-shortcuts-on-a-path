import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols15_0 : List Nat := columnHints% 30 11 25
private theorem check15_0 : sample.check ((11,25),1447) entries=true := by
  apply check_from_cache sample ((11,25),1447) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 30 11 26
private theorem check15_1 : sample.check ((11,26),1414) entries=true := by
  apply check_from_cache sample ((11,26),1414) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 30 11 27
private theorem check15_2 : sample.check ((11,27),1366) entries=true := by
  apply check_from_cache sample ((11,27),1366) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 30 11 28
private theorem check15_3 : sample.check ((11,28),1280) entries=true := by
  apply check_from_cache sample ((11,28),1280) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_4 : sample.check ((11,29),1176) entries=true := by decide +kernel
private theorem check15_5 : sample.check ((12,19),1004) entries=true := by decide +kernel
private theorem check15_6 : sample.check ((12,20),1122) entries=true := by decide +kernel
private theorem check15_7 : sample.check ((12,21),1208) entries=true := by decide +kernel
private def cols15_8 : List Nat := columnHints% 30 12 22
private theorem check15_8 : sample.check ((12,22),1286) entries=true := by
  apply check_from_cache sample ((12,22),1286) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 30 12 23
private theorem check15_9 : sample.check ((12,23),1330) entries=true := by
  apply check_from_cache sample ((12,23),1330) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 30 12 24
private theorem check15_10 : sample.check ((12,24),1363) entries=true := by
  apply check_from_cache sample ((12,24),1363) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 30 12 25
private theorem check15_11 : sample.check ((12,25),1360) entries=true := by
  apply check_from_cache sample ((12,25),1360) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,25),1447) entries && (sample.check ((11,26),1414) entries && (sample.check ((11,27),1366) entries && (sample.check ((11,28),1280) entries && (sample.check ((11,29),1176) entries && (sample.check ((12,19),1004) entries && (sample.check ((12,20),1122) entries && (sample.check ((12,21),1208) entries && (sample.check ((12,22),1286) entries && (sample.check ((12,23),1330) entries && (sample.check ((12,24),1363) entries && (sample.check ((12,25),1360) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N30
