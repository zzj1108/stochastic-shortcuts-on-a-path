import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols5_0 : List Nat := columnHints% 43 5 27
private theorem check5_0 : sample.check ((5,27),4501) entries=true := by
  apply check_from_cache sample ((5,27),4501) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 43 5 28
private theorem check5_1 : sample.check ((5,28),4620) entries=true := by
  apply check_from_cache sample ((5,28),4620) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 43 5 29
private theorem check5_2 : sample.check ((5,29),4737) entries=true := by
  apply check_from_cache sample ((5,29),4737) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 43 5 30
private theorem check5_3 : sample.check ((5,30),4820) entries=true := by
  apply check_from_cache sample ((5,30),4820) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 43 5 31
private theorem check5_4 : sample.check ((5,31),4898) entries=true := by
  apply check_from_cache sample ((5,31),4898) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 43 5 32
private theorem check5_5 : sample.check ((5,32),4940) entries=true := by
  apply check_from_cache sample ((5,32),4940) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 43 5 33
private theorem check5_6 : sample.check ((5,33),4974) entries=true := by
  apply check_from_cache sample ((5,33),4974) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 43 5 34
private theorem check5_7 : sample.check ((5,34),4970) entries=true := by
  apply check_from_cache sample ((5,34),4970) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 43 5 35
private theorem check5_8 : sample.check ((5,35),4955) entries=true := by
  apply check_from_cache sample ((5,35),4955) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 43 5 36
private theorem check5_9 : sample.check ((5,36),4900) entries=true := by
  apply check_from_cache sample ((5,36),4900) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 43 5 37
private theorem check5_10 : sample.check ((5,37),4831) entries=true := by
  apply check_from_cache sample ((5,37),4831) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 43 5 38
private theorem check5_11 : sample.check ((5,38),4720) entries=true := by
  apply check_from_cache sample ((5,38),4720) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,27),4501) entries && (sample.check ((5,28),4620) entries && (sample.check ((5,29),4737) entries && (sample.check ((5,30),4820) entries && (sample.check ((5,31),4898) entries && (sample.check ((5,32),4940) entries && (sample.check ((5,33),4974) entries && (sample.check ((5,34),4970) entries && (sample.check ((5,35),4955) entries && (sample.check ((5,36),4900) entries && (sample.check ((5,37),4831) entries && (sample.check ((5,38),4720) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N43
