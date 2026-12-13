import Appendix.RC19Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private def cols7_0 : List Nat := columnHints% 19 7 13
private theorem check7_0 : sample.check ((7,13),297) entries=true := by
  apply check_from_cache sample ((7,13),297) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 19 7 14
private theorem check7_1 : sample.check ((7,14),320) entries=true := by
  apply check_from_cache sample ((7,14),320) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 19 7 15
private theorem check7_2 : sample.check ((7,15),337) entries=true := by
  apply check_from_cache sample ((7,15),337) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 19 7 16
private theorem check7_3 : sample.check ((7,16),332) entries=true := by
  apply check_from_cache sample ((7,16),332) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 19 7 17
private theorem check7_4 : sample.check ((7,17),318) entries=true := by
  apply check_from_cache sample ((7,17),318) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 19 7 18
private theorem check7_5 : sample.check ((7,18),280) entries=true := by
  apply check_from_cache sample ((7,18),280) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_6 : sample.check ((8,11),144) entries=true := by decide +kernel
private theorem check7_7 : sample.check ((8,12),205) entries=true := by decide +kernel
private def cols7_8 : List Nat := columnHints% 19 8 13
private theorem check7_8 : sample.check ((8,13),246) entries=true := by
  apply check_from_cache sample ((8,13),246) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 19 8 14
private theorem check7_9 : sample.check ((8,14),282) entries=true := by
  apply check_from_cache sample ((8,14),282) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 19 8 15
private theorem check7_10 : sample.check ((8,15),296) entries=true := by
  apply check_from_cache sample ((8,15),296) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 19 8 16
private theorem check7_11 : sample.check ((8,16),302) entries=true := by
  apply check_from_cache sample ((8,16),302) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,13),297) entries && (sample.check ((7,14),320) entries && (sample.check ((7,15),337) entries && (sample.check ((7,16),332) entries && (sample.check ((7,17),318) entries && (sample.check ((7,18),280) entries && (sample.check ((8,11),144) entries && (sample.check ((8,12),205) entries && (sample.check ((8,13),246) entries && (sample.check ((8,14),282) entries && (sample.check ((8,15),296) entries && (sample.check ((8,16),302) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N19
