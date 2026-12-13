import Appendix.RC23Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private def cols7_0 : List Nat := columnHints% 23 6 20
private theorem check7_0 : sample.check ((6,20),688) entries=true := by
  apply check_from_cache sample ((6,20),688) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 23 6 21
private theorem check7_1 : sample.check ((6,21),644) entries=true := by
  apply check_from_cache sample ((6,21),644) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 23 6 22
private theorem check7_2 : sample.check ((6,22),588) entries=true := by
  apply check_from_cache sample ((6,22),588) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_3 : sample.check ((7,12),390) entries=true := by decide +kernel
private def cols7_4 : List Nat := columnHints% 23 7 13
private theorem check7_4 : sample.check ((7,13),473) entries=true := by
  apply check_from_cache sample ((7,13),473) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 23 7 14
private theorem check7_5 : sample.check ((7,14),536) entries=true := by
  apply check_from_cache sample ((7,14),536) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 23 7 15
private theorem check7_6 : sample.check ((7,15),597) entries=true := by
  apply check_from_cache sample ((7,15),597) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 23 7 16
private theorem check7_7 : sample.check ((7,16),636) entries=true := by
  apply check_from_cache sample ((7,16),636) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 23 7 17
private theorem check7_8 : sample.check ((7,17),670) entries=true := by
  apply check_from_cache sample ((7,17),670) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 23 7 18
private theorem check7_9 : sample.check ((7,18),680) entries=true := by
  apply check_from_cache sample ((7,18),680) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 23 7 19
private theorem check7_10 : sample.check ((7,19),682) entries=true := by
  apply check_from_cache sample ((7,19),682) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 23 7 20
private theorem check7_11 : sample.check ((7,20),658) entries=true := by
  apply check_from_cache sample ((7,20),658) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,20),688) entries && (sample.check ((6,21),644) entries && (sample.check ((6,22),588) entries && (sample.check ((7,12),390) entries && (sample.check ((7,13),473) entries && (sample.check ((7,14),536) entries && (sample.check ((7,15),597) entries && (sample.check ((7,16),636) entries && (sample.check ((7,17),670) entries && (sample.check ((7,18),680) entries && (sample.check ((7,19),682) entries && (sample.check ((7,20),658) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N23
