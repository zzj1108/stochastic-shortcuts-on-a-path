import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols18_0 : List Nat := columnHints% 40 12 26
private theorem check18_0 : sample.check ((12,26),3393) entries=true := by
  apply check_from_cache sample ((12,26),3393) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 40 12 27
private theorem check18_1 : sample.check ((12,27),3528) entries=true := by
  apply check_from_cache sample ((12,27),3528) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 40 12 28
private theorem check18_2 : sample.check ((12,28),3656) entries=true := by
  apply check_from_cache sample ((12,28),3656) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 40 12 29
private theorem check18_3 : sample.check ((12,29),3744) entries=true := by
  apply check_from_cache sample ((12,29),3744) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 40 12 30
private theorem check18_4 : sample.check ((12,30),3822) entries=true := by
  apply check_from_cache sample ((12,30),3822) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 40 12 31
private theorem check18_5 : sample.check ((12,31),3858) entries=true := by
  apply check_from_cache sample ((12,31),3858) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 40 12 32
private theorem check18_6 : sample.check ((12,32),3881) entries=true := by
  apply check_from_cache sample ((12,32),3881) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 40 12 33
private theorem check18_7 : sample.check ((12,33),3860) entries=true := by
  apply check_from_cache sample ((12,33),3860) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 40 12 34
private theorem check18_8 : sample.check ((12,34),3823) entries=true := by
  apply check_from_cache sample ((12,34),3823) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 40 12 35
private theorem check18_9 : sample.check ((12,35),3740) entries=true := by
  apply check_from_cache sample ((12,35),3740) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 40 12 36
private theorem check18_10 : sample.check ((12,36),3638) entries=true := by
  apply check_from_cache sample ((12,36),3638) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 40 12 37
private theorem check18_11 : sample.check ((12,37),3488) entries=true := by
  apply check_from_cache sample ((12,37),3488) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,26),3393) entries && (sample.check ((12,27),3528) entries && (sample.check ((12,28),3656) entries && (sample.check ((12,29),3744) entries && (sample.check ((12,30),3822) entries && (sample.check ((12,31),3858) entries && (sample.check ((12,32),3881) entries && (sample.check ((12,33),3860) entries && (sample.check ((12,34),3823) entries && (sample.check ((12,35),3740) entries && (sample.check ((12,36),3638) entries && (sample.check ((12,37),3488) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N40
