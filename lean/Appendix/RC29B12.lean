import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols12_0 : List Nat := columnHints% 29 10 25
private theorem check12_0 : sample.check ((10,25),1316) entries=true := by
  apply check_from_cache sample ((10,25),1316) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 29 10 26
private theorem check12_1 : sample.check ((10,26),1272) entries=true := by
  apply check_from_cache sample ((10,26),1272) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_2 : sample.check ((10,27),1192) entries=true := by decide +kernel
private theorem check12_3 : sample.check ((10,28),1095) entries=true := by decide +kernel
private theorem check12_4 : sample.check ((11,19),1043) entries=true := by decide +kernel
private theorem check12_5 : sample.check ((11,20),1124) entries=true := by decide +kernel
private theorem check12_6 : sample.check ((11,21),1198) entries=true := by decide +kernel
private def cols12_7 : List Nat := columnHints% 29 11 22
private theorem check12_7 : sample.check ((11,22),1240) entries=true := by
  apply check_from_cache sample ((11,22),1240) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 29 11 23
private theorem check12_8 : sample.check ((11,23),1272) entries=true := by
  apply check_from_cache sample ((11,23),1272) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 29 11 24
private theorem check12_9 : sample.check ((11,24),1270) entries=true := by
  apply check_from_cache sample ((11,24),1270) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_10 : sample.check ((11,25),1255) entries=true := by decide +kernel
private theorem check12_11 : sample.check ((11,26),1204) entries=true := by decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,25),1316) entries && (sample.check ((10,26),1272) entries && (sample.check ((10,27),1192) entries && (sample.check ((10,28),1095) entries && (sample.check ((11,19),1043) entries && (sample.check ((11,20),1124) entries && (sample.check ((11,21),1198) entries && (sample.check ((11,22),1240) entries && (sample.check ((11,23),1272) entries && (sample.check ((11,24),1270) entries && (sample.check ((11,25),1255) entries && (sample.check ((11,26),1204) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N29
