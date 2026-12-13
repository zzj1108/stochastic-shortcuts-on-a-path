import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols26_0 : List Nat := columnHints% 58 18 49
private theorem check26_0 : sample.check ((18,49),11920) entries=true := by
  apply check_from_cache sample ((18,49),11920) cols26_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_1 : List Nat := columnHints% 58 18 50
private theorem check26_1 : sample.check ((18,50),11802) entries=true := by
  apply check_from_cache sample ((18,50),11802) cols26_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check26_2 : sample.check ((18,51),11616) entries=true := by decide +kernel
private theorem check26_3 : sample.check ((18,52),11402) entries=true := by decide +kernel
private theorem check26_4 : sample.check ((18,53),11118) entries=true := by decide +kernel
private theorem check26_5 : sample.check ((18,54),10803) entries=true := by decide +kernel
private theorem check26_6 : sample.check ((19,40),10860) entries=true := by decide +kernel
private theorem check26_7 : sample.check ((19,41),11125) entries=true := by decide +kernel
private theorem check26_8 : sample.check ((19,42),11330) entries=true := by decide +kernel
private theorem check26_9 : sample.check ((19,43),11520) entries=true := by decide +kernel
private theorem check26_10 : sample.check ((19,44),11648) entries=true := by decide +kernel
private def cols26_11 : List Nat := columnHints% 58 19 45
private theorem check26_11 : sample.check ((19,45),11758) entries=true := by
  apply check_from_cache sample ((19,45),11758) cols26_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block26 : group26.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,49),11920) entries && (sample.check ((18,50),11802) entries && (sample.check ((18,51),11616) entries && (sample.check ((18,52),11402) entries && (sample.check ((18,53),11118) entries && (sample.check ((18,54),10803) entries && (sample.check ((19,40),10860) entries && (sample.check ((19,41),11125) entries && (sample.check ((19,42),11330) entries && (sample.check ((19,43),11520) entries && (sample.check ((19,44),11648) entries && (sample.check ((19,45),11758) entries && (true)))))))))))))=true
  simp only [check26_0,check26_1,check26_2,check26_3,check26_4,check26_5,check26_6,check26_7,check26_8,check26_9,check26_10,check26_11,Bool.true_and]
end Shortcuts.Appendix.N58
