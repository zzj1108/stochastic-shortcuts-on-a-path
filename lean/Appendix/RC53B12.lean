import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols12_0 : List Nat := columnHints% 53 10 46
private theorem check12_0 : sample.check ((10,46),9393) entries=true := by
  apply check_from_cache sample ((10,46),9393) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 53 10 47
private theorem check12_1 : sample.check ((10,47),9210) entries=true := by
  apply check_from_cache sample ((10,47),9210) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 53 10 48
private theorem check12_2 : sample.check ((10,48),9004) entries=true := by
  apply check_from_cache sample ((10,48),9004) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 53 10 49
private theorem check12_3 : sample.check ((10,49),8740) entries=true := by
  apply check_from_cache sample ((10,49),8740) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 53 10 50
private theorem check12_4 : sample.check ((10,50),8450) entries=true := by
  apply check_from_cache sample ((10,50),8450) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 53 11 32
private theorem check12_5 : sample.check ((11,32),8250) entries=true := by
  apply check_from_cache sample ((11,32),8250) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 53 11 33
private theorem check12_6 : sample.check ((11,33),8525) entries=true := by
  apply check_from_cache sample ((11,33),8525) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 53 11 34
private theorem check12_7 : sample.check ((11,34),8756) entries=true := by
  apply check_from_cache sample ((11,34),8756) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 53 11 35
private theorem check12_8 : sample.check ((11,35),8983) entries=true := by
  apply check_from_cache sample ((11,35),8983) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 53 11 36
private theorem check12_9 : sample.check ((11,36),9164) entries=true := by
  apply check_from_cache sample ((11,36),9164) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 53 11 37
private theorem check12_10 : sample.check ((11,37),9338) entries=true := by
  apply check_from_cache sample ((11,37),9338) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 53 11 38
private theorem check12_11 : sample.check ((11,38),9464) entries=true := by
  apply check_from_cache sample ((11,38),9464) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,46),9393) entries && (sample.check ((10,47),9210) entries && (sample.check ((10,48),9004) entries && (sample.check ((10,49),8740) entries && (sample.check ((10,50),8450) entries && (sample.check ((11,32),8250) entries && (sample.check ((11,33),8525) entries && (sample.check ((11,34),8756) entries && (sample.check ((11,35),8983) entries && (sample.check ((11,36),9164) entries && (sample.check ((11,37),9338) entries && (sample.check ((11,38),9464) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N53
