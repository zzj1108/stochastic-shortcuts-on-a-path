import Appendix.RC23Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private theorem check9_0 : sample.check ((9,14),398) entries=true := by decide +kernel
private theorem check9_1 : sample.check ((9,15),473) entries=true := by decide +kernel
private theorem check9_2 : sample.check ((9,16),524) entries=true := by decide +kernel
private def cols9_3 : List Nat := columnHints% 23 9 17
private theorem check9_3 : sample.check ((9,17),569) entries=true := by
  apply check_from_cache sample ((9,17),569) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 23 9 18
private theorem check9_4 : sample.check ((9,18),588) entries=true := by
  apply check_from_cache sample ((9,18),588) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 23 9 19
private theorem check9_5 : sample.check ((9,19),598) entries=true := by
  apply check_from_cache sample ((9,19),598) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 23 9 20
private theorem check9_6 : sample.check ((9,20),580) entries=true := by
  apply check_from_cache sample ((9,20),580) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_7 : sample.check ((9,21),550) entries=true := by decide +kernel
private theorem check9_8 : sample.check ((9,22),490) entries=true := by decide +kernel
private theorem check9_9 : sample.check ((10,15),390) entries=true := by decide +kernel
private theorem check9_10 : sample.check ((10,16),458) entries=true := by decide +kernel
private theorem check9_11 : sample.check ((10,17),500) entries=true := by decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,14),398) entries && (sample.check ((9,15),473) entries && (sample.check ((9,16),524) entries && (sample.check ((9,17),569) entries && (sample.check ((9,18),588) entries && (sample.check ((9,19),598) entries && (sample.check ((9,20),580) entries && (sample.check ((9,21),550) entries && (sample.check ((9,22),490) entries && (sample.check ((10,15),390) entries && (sample.check ((10,16),458) entries && (sample.check ((10,17),500) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N23
