import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols7_0 : List Nat := columnHints% 43 6 34
private theorem check7_0 : sample.check ((6,34),5055) entries=true := by
  apply check_from_cache sample ((6,34),5055) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 43 6 35
private theorem check7_1 : sample.check ((6,35),5026) entries=true := by
  apply check_from_cache sample ((6,35),5026) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 43 6 36
private theorem check7_2 : sample.check ((6,36),4984) entries=true := by
  apply check_from_cache sample ((6,36),4984) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 43 6 37
private theorem check7_3 : sample.check ((6,37),4900) entries=true := by
  apply check_from_cache sample ((6,37),4900) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 43 6 38
private theorem check7_4 : sample.check ((6,38),4800) entries=true := by
  apply check_from_cache sample ((6,38),4800) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 43 6 39
private theorem check7_5 : sample.check ((6,39),4656) entries=true := by
  apply check_from_cache sample ((6,39),4656) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 43 6 40
private theorem check7_6 : sample.check ((6,40),4493) entries=true := by
  apply check_from_cache sample ((6,40),4493) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 43 6 41
private theorem check7_7 : sample.check ((6,41),4284) entries=true := by
  apply check_from_cache sample ((6,41),4284) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 43 7 25
private theorem check7_8 : sample.check ((7,25),4252) entries=true := by
  apply check_from_cache sample ((7,25),4252) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 43 7 26
private theorem check7_9 : sample.check ((7,26),4416) entries=true := by
  apply check_from_cache sample ((7,26),4416) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 43 7 27
private theorem check7_10 : sample.check ((7,27),4580) entries=true := by
  apply check_from_cache sample ((7,27),4580) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 43 7 28
private theorem check7_11 : sample.check ((7,28),4710) entries=true := by
  apply check_from_cache sample ((7,28),4710) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,34),5055) entries && (sample.check ((6,35),5026) entries && (sample.check ((6,36),4984) entries && (sample.check ((6,37),4900) entries && (sample.check ((6,38),4800) entries && (sample.check ((6,39),4656) entries && (sample.check ((6,40),4493) entries && (sample.check ((6,41),4284) entries && (sample.check ((7,25),4252) entries && (sample.check ((7,26),4416) entries && (sample.check ((7,27),4580) entries && (sample.check ((7,28),4710) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N43
