import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols5_0 : List Nat := columnHints% 51 6 36
private theorem check5_0 : sample.check ((6,36),8176) entries=true := by
  apply check_from_cache sample ((6,36),8176) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 51 6 37
private theorem check5_1 : sample.check ((6,37),8260) entries=true := by
  apply check_from_cache sample ((6,37),8260) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 51 6 38
private theorem check5_2 : sample.check ((6,38),8336) entries=true := by
  apply check_from_cache sample ((6,38),8336) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 51 6 39
private theorem check5_3 : sample.check ((6,39),8368) entries=true := by
  apply check_from_cache sample ((6,39),8368) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 51 6 40
private theorem check5_4 : sample.check ((6,40),8389) entries=true := by
  apply check_from_cache sample ((6,40),8389) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 51 6 41
private theorem check5_5 : sample.check ((6,41),8364) entries=true := by
  apply check_from_cache sample ((6,41),8364) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 51 6 42
private theorem check5_6 : sample.check ((6,42),8325) entries=true := by
  apply check_from_cache sample ((6,42),8325) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 51 6 43
private theorem check5_7 : sample.check ((6,43),8238) entries=true := by
  apply check_from_cache sample ((6,43),8238) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 51 6 44
private theorem check5_8 : sample.check ((6,44),8134) entries=true := by
  apply check_from_cache sample ((6,44),8134) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 51 6 45
private theorem check5_9 : sample.check ((6,45),7980) entries=true := by
  apply check_from_cache sample ((6,45),7980) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 51 6 46
private theorem check5_10 : sample.check ((6,46),7806) entries=true := by
  apply check_from_cache sample ((6,46),7806) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 51 6 47
private theorem check5_11 : sample.check ((6,47),7580) entries=true := by
  apply check_from_cache sample ((6,47),7580) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,36),8176) entries && (sample.check ((6,37),8260) entries && (sample.check ((6,38),8336) entries && (sample.check ((6,39),8368) entries && (sample.check ((6,40),8389) entries && (sample.check ((6,41),8364) entries && (sample.check ((6,42),8325) entries && (sample.check ((6,43),8238) entries && (sample.check ((6,44),8134) entries && (sample.check ((6,45),7980) entries && (sample.check ((6,46),7806) entries && (sample.check ((6,47),7580) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N51
