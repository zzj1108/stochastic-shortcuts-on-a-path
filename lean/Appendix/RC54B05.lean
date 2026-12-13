import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols5_0 : List Nat := columnHints% 54 4 51
private theorem check5_0 : sample.check ((4,51),8280) entries=true := by
  apply check_from_cache sample ((4,51),8280) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 54 5 32
private theorem check5_1 : sample.check ((5,32),8372) entries=true := by
  apply check_from_cache sample ((5,32),8372) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 54 5 33
private theorem check5_2 : sample.check ((5,33),8615) entries=true := by
  apply check_from_cache sample ((5,33),8615) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 54 5 34
private theorem check5_3 : sample.check ((5,34),8820) entries=true := by
  apply check_from_cache sample ((5,34),8820) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 54 5 35
private theorem check5_4 : sample.check ((5,35),9025) entries=true := by
  apply check_from_cache sample ((5,35),9025) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 54 5 36
private theorem check5_5 : sample.check ((5,36),9190) entries=true := by
  apply check_from_cache sample ((5,36),9190) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 54 5 37
private theorem check5_6 : sample.check ((5,37),9352) entries=true := by
  apply check_from_cache sample ((5,37),9352) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 54 5 38
private theorem check5_7 : sample.check ((5,38),9472) entries=true := by
  apply check_from_cache sample ((5,38),9472) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 54 5 39
private theorem check5_8 : sample.check ((5,39),9586) entries=true := by
  apply check_from_cache sample ((5,39),9586) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 54 5 40
private theorem check5_9 : sample.check ((5,40),9656) entries=true := by
  apply check_from_cache sample ((5,40),9656) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 54 5 41
private theorem check5_10 : sample.check ((5,41),9717) entries=true := by
  apply check_from_cache sample ((5,41),9717) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 54 5 42
private theorem check5_11 : sample.check ((5,42),9732) entries=true := by
  apply check_from_cache sample ((5,42),9732) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,51),8280) entries && (sample.check ((5,32),8372) entries && (sample.check ((5,33),8615) entries && (sample.check ((5,34),8820) entries && (sample.check ((5,35),9025) entries && (sample.check ((5,36),9190) entries && (sample.check ((5,37),9352) entries && (sample.check ((5,38),9472) entries && (sample.check ((5,39),9586) entries && (sample.check ((5,40),9656) entries && (sample.check ((5,41),9717) entries && (sample.check ((5,42),9732) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N54
