import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols14_0 : List Nat := columnHints% 41 11 31
private theorem check14_0 : sample.check ((11,31),4266) entries=true := by
  apply check_from_cache sample ((11,31),4266) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 41 11 32
private theorem check14_1 : sample.check ((11,32),4290) entries=true := by
  apply check_from_cache sample ((11,32),4290) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 41 11 33
private theorem check14_2 : sample.check ((11,33),4301) entries=true := by
  apply check_from_cache sample ((11,33),4301) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 41 11 34
private theorem check14_3 : sample.check ((11,34),4268) entries=true := by
  apply check_from_cache sample ((11,34),4268) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 41 11 35
private theorem check14_4 : sample.check ((11,35),4219) entries=true := by
  apply check_from_cache sample ((11,35),4219) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 41 11 36
private theorem check14_5 : sample.check ((11,36),4124) entries=true := by
  apply check_from_cache sample ((11,36),4124) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 41 11 37
private theorem check14_6 : sample.check ((11,37),4010) entries=true := by
  apply check_from_cache sample ((11,37),4010) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 41 11 38
private theorem check14_7 : sample.check ((11,38),3848) entries=true := by
  apply check_from_cache sample ((11,38),3848) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_8 : sample.check ((11,39),3664) entries=true := by decide +kernel
private theorem check14_9 : sample.check ((12,26),3598) entries=true := by decide +kernel
private def cols14_10 : List Nat := columnHints% 41 12 27
private theorem check14_10 : sample.check ((12,27),3752) entries=true := by
  apply check_from_cache sample ((12,27),3752) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 41 12 28
private theorem check14_11 : sample.check ((12,28),3900) entries=true := by
  apply check_from_cache sample ((12,28),3900) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,31),4266) entries && (sample.check ((11,32),4290) entries && (sample.check ((11,33),4301) entries && (sample.check ((11,34),4268) entries && (sample.check ((11,35),4219) entries && (sample.check ((11,36),4124) entries && (sample.check ((11,37),4010) entries && (sample.check ((11,38),3848) entries && (sample.check ((11,39),3664) entries && (sample.check ((12,26),3598) entries && (sample.check ((12,27),3752) entries && (sample.check ((12,28),3900) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N41
