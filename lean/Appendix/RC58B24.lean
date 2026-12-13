import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols24_0 : List Nat := columnHints% 58 17 41
private theorem check24_0 : sample.check ((17,41),11658) entries=true := by
  apply check_from_cache sample ((17,41),11658) cols24_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_1 : List Nat := columnHints% 58 17 42
private theorem check24_1 : sample.check ((17,42),11840) entries=true := by
  apply check_from_cache sample ((17,42),11840) cols24_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_2 : List Nat := columnHints% 58 17 43
private theorem check24_2 : sample.check ((17,43),12008) entries=true := by
  apply check_from_cache sample ((17,43),12008) cols24_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_3 : List Nat := columnHints% 58 17 44
private theorem check24_3 : sample.check ((17,44),12116) entries=true := by
  apply check_from_cache sample ((17,44),12116) cols24_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_4 : List Nat := columnHints% 58 17 45
private theorem check24_4 : sample.check ((17,45),12207) entries=true := by
  apply check_from_cache sample ((17,45),12207) cols24_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_5 : List Nat := columnHints% 58 17 46
private theorem check24_5 : sample.check ((17,46),12236) entries=true := by
  apply check_from_cache sample ((17,46),12236) cols24_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_6 : List Nat := columnHints% 58 17 47
private theorem check24_6 : sample.check ((17,47),12245) entries=true := by
  apply check_from_cache sample ((17,47),12245) cols24_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_7 : List Nat := columnHints% 58 17 48
private theorem check24_7 : sample.check ((17,48),12190) entries=true := by
  apply check_from_cache sample ((17,48),12190) cols24_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_8 : List Nat := columnHints% 58 17 49
private theorem check24_8 : sample.check ((17,49),12112) entries=true := by
  apply check_from_cache sample ((17,49),12112) cols24_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_9 : List Nat := columnHints% 58 17 50
private theorem check24_9 : sample.check ((17,50),11968) entries=true := by
  apply check_from_cache sample ((17,50),11968) cols24_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_10 : List Nat := columnHints% 58 17 51
private theorem check24_10 : sample.check ((17,51),11798) entries=true := by
  apply check_from_cache sample ((17,51),11798) cols24_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_11 : List Nat := columnHints% 58 17 52
private theorem check24_11 : sample.check ((17,52),11560) entries=true := by
  apply check_from_cache sample ((17,52),11560) cols24_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,41),11658) entries && (sample.check ((17,42),11840) entries && (sample.check ((17,43),12008) entries && (sample.check ((17,44),12116) entries && (sample.check ((17,45),12207) entries && (sample.check ((17,46),12236) entries && (sample.check ((17,47),12245) entries && (sample.check ((17,48),12190) entries && (sample.check ((17,49),12112) entries && (sample.check ((17,50),11968) entries && (sample.check ((17,51),11798) entries && (sample.check ((17,52),11560) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N58
