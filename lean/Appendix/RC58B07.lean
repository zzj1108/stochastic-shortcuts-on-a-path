import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols7_0 : List Nat := columnHints% 58 7 40
private theorem check7_0 : sample.check ((7,40),11968) entries=true := by
  apply check_from_cache sample ((7,40),11968) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 58 7 41
private theorem check7_1 : sample.check ((7,41),12128) entries=true := by
  apply check_from_cache sample ((7,41),12128) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 58 7 42
private theorem check7_2 : sample.check ((7,42),12240) entries=true := by
  apply check_from_cache sample ((7,42),12240) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 58 7 43
private theorem check7_3 : sample.check ((7,43),12343) entries=true := by
  apply check_from_cache sample ((7,43),12343) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 58 7 44
private theorem check7_4 : sample.check ((7,44),12396) entries=true := by
  apply check_from_cache sample ((7,44),12396) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 58 7 45
private theorem check7_5 : sample.check ((7,45),12437) entries=true := by
  apply check_from_cache sample ((7,45),12437) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 58 7 46
private theorem check7_6 : sample.check ((7,46),12426) entries=true := by
  apply check_from_cache sample ((7,46),12426) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 58 7 47
private theorem check7_7 : sample.check ((7,47),12400) entries=true := by
  apply check_from_cache sample ((7,47),12400) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 58 7 48
private theorem check7_8 : sample.check ((7,48),12320) entries=true := by
  apply check_from_cache sample ((7,48),12320) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 58 7 49
private theorem check7_9 : sample.check ((7,49),12222) entries=true := by
  apply check_from_cache sample ((7,49),12222) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 58 7 50
private theorem check7_10 : sample.check ((7,50),12068) entries=true := by
  apply check_from_cache sample ((7,50),12068) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 58 7 51
private theorem check7_11 : sample.check ((7,51),11893) entries=true := by
  apply check_from_cache sample ((7,51),11893) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,40),11968) entries && (sample.check ((7,41),12128) entries && (sample.check ((7,42),12240) entries && (sample.check ((7,43),12343) entries && (sample.check ((7,44),12396) entries && (sample.check ((7,45),12437) entries && (sample.check ((7,46),12426) entries && (sample.check ((7,47),12400) entries && (sample.check ((7,48),12320) entries && (sample.check ((7,49),12222) entries && (sample.check ((7,50),12068) entries && (sample.check ((7,51),11893) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N58
