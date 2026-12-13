import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols7_0 : List Nat := columnHints% 44 5 28
private theorem check7_0 : sample.check ((5,28),4862) entries=true := by
  apply check_from_cache sample ((5,28),4862) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 44 5 29
private theorem check7_1 : sample.check ((5,29),4996) entries=true := by
  apply check_from_cache sample ((5,29),4996) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 44 5 30
private theorem check7_2 : sample.check ((5,30),5096) entries=true := by
  apply check_from_cache sample ((5,30),5096) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 44 5 31
private theorem check7_3 : sample.check ((5,31),5192) entries=true := by
  apply check_from_cache sample ((5,31),5192) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 44 5 32
private theorem check7_4 : sample.check ((5,32),5252) entries=true := by
  apply check_from_cache sample ((5,32),5252) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 44 5 33
private theorem check7_5 : sample.check ((5,33),5305) entries=true := by
  apply check_from_cache sample ((5,33),5305) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 44 5 34
private theorem check7_6 : sample.check ((5,34),5320) entries=true := by
  apply check_from_cache sample ((5,34),5320) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 44 5 35
private theorem check7_7 : sample.check ((5,35),5325) entries=true := by
  apply check_from_cache sample ((5,35),5325) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 44 5 36
private theorem check7_8 : sample.check ((5,36),5290) entries=true := by
  apply check_from_cache sample ((5,36),5290) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 44 5 37
private theorem check7_9 : sample.check ((5,37),5242) entries=true := by
  apply check_from_cache sample ((5,37),5242) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 44 5 38
private theorem check7_10 : sample.check ((5,38),5152) entries=true := by
  apply check_from_cache sample ((5,38),5152) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 44 5 39
private theorem check7_11 : sample.check ((5,39),5046) entries=true := by
  apply check_from_cache sample ((5,39),5046) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,28),4862) entries && (sample.check ((5,29),4996) entries && (sample.check ((5,30),5096) entries && (sample.check ((5,31),5192) entries && (sample.check ((5,32),5252) entries && (sample.check ((5,33),5305) entries && (sample.check ((5,34),5320) entries && (sample.check ((5,35),5325) entries && (sample.check ((5,36),5290) entries && (sample.check ((5,37),5242) entries && (sample.check ((5,38),5152) entries && (sample.check ((5,39),5046) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N44
