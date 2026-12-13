import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols14_0 : List Nat := columnHints% 43 11 32
private theorem check14_0 : sample.check ((11,32),4950) entries=true := by
  apply check_from_cache sample ((11,32),4950) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 43 11 33
private theorem check14_1 : sample.check ((11,33),5005) entries=true := by
  apply check_from_cache sample ((11,33),5005) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 43 11 34
private theorem check14_2 : sample.check ((11,34),5016) entries=true := by
  apply check_from_cache sample ((11,34),5016) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 43 11 35
private theorem check14_3 : sample.check ((11,35),5013) entries=true := by
  apply check_from_cache sample ((11,35),5013) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 43 11 36
private theorem check14_4 : sample.check ((11,36),4964) entries=true := by
  apply check_from_cache sample ((11,36),4964) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 43 11 37
private theorem check14_5 : sample.check ((11,37),4898) entries=true := by
  apply check_from_cache sample ((11,37),4898) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 43 11 38
private theorem check14_6 : sample.check ((11,38),4784) entries=true := by
  apply check_from_cache sample ((11,38),4784) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 43 11 39
private theorem check14_7 : sample.check ((11,39),4650) entries=true := by
  apply check_from_cache sample ((11,39),4650) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 43 11 40
private theorem check14_8 : sample.check ((11,40),4466) entries=true := by
  apply check_from_cache sample ((11,40),4466) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 43 11 41
private theorem check14_9 : sample.check ((11,41),4259) entries=true := by
  apply check_from_cache sample ((11,41),4259) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_10 : sample.check ((12,27),4200) entries=true := by decide +kernel
private def cols14_11 : List Nat := columnHints% 43 12 28
private theorem check14_11 : sample.check ((12,28),4388) entries=true := by
  apply check_from_cache sample ((12,28),4388) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,32),4950) entries && (sample.check ((11,33),5005) entries && (sample.check ((11,34),5016) entries && (sample.check ((11,35),5013) entries && (sample.check ((11,36),4964) entries && (sample.check ((11,37),4898) entries && (sample.check ((11,38),4784) entries && (sample.check ((11,39),4650) entries && (sample.check ((11,40),4466) entries && (sample.check ((11,41),4259) entries && (sample.check ((12,27),4200) entries && (sample.check ((12,28),4388) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N43
