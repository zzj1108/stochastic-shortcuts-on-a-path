import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private theorem check0_0 : sample.check ((5,38),8608) entries=true := by decide +kernel
private def cols0_1 : List Nat := columnHints% 52 5 39
private theorem check0_1 : sample.check ((5,39),8678) entries=true := by
  apply check_from_cache sample ((5,39),8678) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check0_2 : sample.check ((5,40),8704) entries=true := by decide +kernel
private theorem check0_3 : sample.check ((5,41),8719) entries=true := by decide +kernel
private theorem check0_4 : sample.check ((5,42),8688) entries=true := by decide +kernel
private theorem check0_5 : sample.check ((5,43),8643) entries=true := by decide +kernel
private theorem check0_6 : sample.check ((6,36),8575) entries=true := by decide +kernel
private def cols0_7 : List Nat := columnHints% 52 6 37
private theorem check0_7 : sample.check ((6,37),8680) entries=true := by
  apply check_from_cache sample ((6,37),8680) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 52 6 38
private theorem check0_8 : sample.check ((6,38),8778) entries=true := by
  apply check_from_cache sample ((6,38),8778) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 52 6 39
private theorem check0_9 : sample.check ((6,39),8832) entries=true := by
  apply check_from_cache sample ((6,39),8832) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 52 6 40
private theorem check0_10 : sample.check ((6,40),8876) entries=true := by
  apply check_from_cache sample ((6,40),8876) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 52 6 41
private theorem check0_11 : sample.check ((6,41),8874) entries=true := by
  apply check_from_cache sample ((6,41),8874) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,38),8608) entries && (sample.check ((5,39),8678) entries && (sample.check ((5,40),8704) entries && (sample.check ((5,41),8719) entries && (sample.check ((5,42),8688) entries && (sample.check ((5,43),8643) entries && (sample.check ((6,36),8575) entries && (sample.check ((6,37),8680) entries && (sample.check ((6,38),8778) entries && (sample.check ((6,39),8832) entries && (sample.check ((6,40),8876) entries && (sample.check ((6,41),8874) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N52
