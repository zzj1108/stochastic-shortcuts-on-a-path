import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private theorem check11_0 : sample.check ((10,16),517) entries=true := by decide +kernel
private def cols11_1 : List Nat := columnHints% 24 10 17
private theorem check11_1 : sample.check ((10,17),572) entries=true := by
  apply check_from_cache sample ((10,17),572) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 24 10 18
private theorem check11_2 : sample.check ((10,18),620) entries=true := by
  apply check_from_cache sample ((10,18),620) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 24 10 19
private theorem check11_3 : sample.check ((10,19),640) entries=true := by
  apply check_from_cache sample ((10,19),640) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 24 10 20
private theorem check11_4 : sample.check ((10,20),650) entries=true := by
  apply check_from_cache sample ((10,20),650) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 24 10 21
private theorem check11_5 : sample.check ((10,21),630) entries=true := by
  apply check_from_cache sample ((10,21),630) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_6 : sample.check ((10,22),597) entries=true := by decide +kernel
private theorem check11_7 : sample.check ((10,23),532) entries=true := by decide +kernel
private theorem check11_8 : sample.check ((11,16),424) entries=true := by decide +kernel
private theorem check11_9 : sample.check ((11,17),497) entries=true := by decide +kernel
private theorem check11_10 : sample.check ((11,18),542) entries=true := by decide +kernel
private theorem check11_11 : sample.check ((11,19),578) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,16),517) entries && (sample.check ((10,17),572) entries && (sample.check ((10,18),620) entries && (sample.check ((10,19),640) entries && (sample.check ((10,20),650) entries && (sample.check ((10,21),630) entries && (sample.check ((10,22),597) entries && (sample.check ((10,23),532) entries && (sample.check ((11,16),424) entries && (sample.check ((11,17),497) entries && (sample.check ((11,18),542) entries && (sample.check ((11,19),578) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N24
