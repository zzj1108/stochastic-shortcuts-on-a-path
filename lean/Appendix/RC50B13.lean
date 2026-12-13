import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols13_0 : List Nat := columnHints% 50 9 37
private theorem check13_0 : sample.check ((9,37),8047) entries=true := by
  apply check_from_cache sample ((9,37),8047) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 50 9 38
private theorem check13_1 : sample.check ((9,38),8092) entries=true := by
  apply check_from_cache sample ((9,38),8092) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 50 9 39
private theorem check13_2 : sample.check ((9,39),8125) entries=true := by
  apply check_from_cache sample ((9,39),8125) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 50 9 40
private theorem check13_3 : sample.check ((9,40),8110) entries=true := by
  apply check_from_cache sample ((9,40),8110) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 50 9 41
private theorem check13_4 : sample.check ((9,41),8080) entries=true := by
  apply check_from_cache sample ((9,41),8080) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 50 9 42
private theorem check13_5 : sample.check ((9,42),8000) entries=true := by
  apply check_from_cache sample ((9,42),8000) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 50 9 43
private theorem check13_6 : sample.check ((9,43),7902) entries=true := by
  apply check_from_cache sample ((9,43),7902) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 50 9 44
private theorem check13_7 : sample.check ((9,44),7752) entries=true := by
  apply check_from_cache sample ((9,44),7752) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 50 9 45
private theorem check13_8 : sample.check ((9,45),7581) entries=true := by
  apply check_from_cache sample ((9,45),7581) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 50 9 46
private theorem check13_9 : sample.check ((9,46),7356) entries=true := by
  apply check_from_cache sample ((9,46),7356) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 50 9 47
private theorem check13_10 : sample.check ((9,47),7107) entries=true := by
  apply check_from_cache sample ((9,47),7107) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 50 9 48
private theorem check13_11 : sample.check ((9,48),6802) entries=true := by
  apply check_from_cache sample ((9,48),6802) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,37),8047) entries && (sample.check ((9,38),8092) entries && (sample.check ((9,39),8125) entries && (sample.check ((9,40),8110) entries && (sample.check ((9,41),8080) entries && (sample.check ((9,42),8000) entries && (sample.check ((9,43),7902) entries && (sample.check ((9,44),7752) entries && (sample.check ((9,45),7581) entries && (sample.check ((9,46),7356) entries && (sample.check ((9,47),7107) entries && (sample.check ((9,48),6802) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N50
