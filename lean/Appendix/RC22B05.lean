import Appendix.RC22Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private def cols5_0 : List Nat := columnHints% 22 6 20
private theorem check5_0 : sample.check ((6,20),561) entries=true := by
  apply check_from_cache sample ((6,20),561) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_1 : sample.check ((6,21),504) entries=true := by decide +kernel
private theorem check5_2 : sample.check ((7,15),532) entries=true := by decide +kernel
private def cols5_3 : List Nat := columnHints% 22 7 16
private theorem check5_3 : sample.check ((7,16),560) entries=true := by
  apply check_from_cache sample ((7,16),560) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 22 7 17
private theorem check5_4 : sample.check ((7,17),582) entries=true := by
  apply check_from_cache sample ((7,17),582) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 22 7 18
private theorem check5_5 : sample.check ((7,18),580) entries=true := by
  apply check_from_cache sample ((7,18),580) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_6 : sample.check ((7,19),569) entries=true := by decide +kernel
private theorem check5_7 : sample.check ((7,20),532) entries=true := by decide +kernel
private theorem check5_8 : sample.check ((8,16),518) entries=true := by decide +kernel
private theorem check5_9 : sample.check ((8,17),536) entries=true := by decide +kernel
private theorem check5_10 : sample.check ((8,18),546) entries=true := by decide +kernel
private theorem check5_11 : sample.check ((8,19),530) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,20),561) entries && (sample.check ((6,21),504) entries && (sample.check ((7,15),532) entries && (sample.check ((7,16),560) entries && (sample.check ((7,17),582) entries && (sample.check ((7,18),580) entries && (sample.check ((7,19),569) entries && (sample.check ((7,20),532) entries && (sample.check ((8,16),518) entries && (sample.check ((8,17),536) entries && (sample.check ((8,18),546) entries && (sample.check ((8,19),530) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N22
