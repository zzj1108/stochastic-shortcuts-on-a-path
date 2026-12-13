import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols12_0 : List Nat := columnHints% 51 10 46
private theorem check12_0 : sample.check ((10,46),8045) entries=true := by
  apply check_from_cache sample ((10,46),8045) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 51 10 47
private theorem check12_1 : sample.check ((10,47),7806) entries=true := by
  apply check_from_cache sample ((10,47),7806) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 51 10 48
private theorem check12_2 : sample.check ((10,48),7542) entries=true := by
  apply check_from_cache sample ((10,48),7542) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 51 11 31
private theorem check12_3 : sample.check ((11,31),7356) entries=true := by
  apply check_from_cache sample ((11,31),7356) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 51 11 32
private theorem check12_4 : sample.check ((11,32),7590) entries=true := by
  apply check_from_cache sample ((11,32),7590) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 51 11 33
private theorem check12_5 : sample.check ((11,33),7821) entries=true := by
  apply check_from_cache sample ((11,33),7821) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 51 11 34
private theorem check12_6 : sample.check ((11,34),8008) entries=true := by
  apply check_from_cache sample ((11,34),8008) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 51 11 35
private theorem check12_7 : sample.check ((11,35),8189) entries=true := by
  apply check_from_cache sample ((11,35),8189) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 51 11 36
private theorem check12_8 : sample.check ((11,36),8324) entries=true := by
  apply check_from_cache sample ((11,36),8324) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 51 11 37
private theorem check12_9 : sample.check ((11,37),8450) entries=true := by
  apply check_from_cache sample ((11,37),8450) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 51 11 38
private theorem check12_10 : sample.check ((11,38),8528) entries=true := by
  apply check_from_cache sample ((11,38),8528) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 51 11 39
private theorem check12_11 : sample.check ((11,39),8594) entries=true := by
  apply check_from_cache sample ((11,39),8594) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,46),8045) entries && (sample.check ((10,47),7806) entries && (sample.check ((10,48),7542) entries && (sample.check ((11,31),7356) entries && (sample.check ((11,32),7590) entries && (sample.check ((11,33),7821) entries && (sample.check ((11,34),8008) entries && (sample.check ((11,35),8189) entries && (sample.check ((11,36),8324) entries && (sample.check ((11,37),8450) entries && (sample.check ((11,38),8528) entries && (sample.check ((11,39),8594) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N51
