import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols7_0 : List Nat := columnHints% 59 8 44
private theorem check7_0 : sample.check ((8,44),13157) entries=true := by
  apply check_from_cache sample ((8,44),13157) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 59 8 45
private theorem check7_1 : sample.check ((8,45),13206) entries=true := by
  apply check_from_cache sample ((8,45),13206) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 59 8 46
private theorem check7_2 : sample.check ((8,46),13242) entries=true := by
  apply check_from_cache sample ((8,46),13242) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 59 8 47
private theorem check7_3 : sample.check ((8,47),13224) entries=true := by
  apply check_from_cache sample ((8,47),13224) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 59 8 48
private theorem check7_4 : sample.check ((8,48),13190) entries=true := by
  apply check_from_cache sample ((8,48),13190) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 59 8 49
private theorem check7_5 : sample.check ((8,49),13100) entries=true := by
  apply check_from_cache sample ((8,49),13100) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 59 8 50
private theorem check7_6 : sample.check ((8,50),12991) entries=true := by
  apply check_from_cache sample ((8,50),12991) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 59 8 51
private theorem check7_7 : sample.check ((8,51),12824) entries=true := by
  apply check_from_cache sample ((8,51),12824) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 59 8 52
private theorem check7_8 : sample.check ((8,52),12635) entries=true := by
  apply check_from_cache sample ((8,52),12635) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 59 8 53
private theorem check7_9 : sample.check ((8,53),12386) entries=true := by
  apply check_from_cache sample ((8,53),12386) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 59 8 54
private theorem check7_10 : sample.check ((8,54),12112) entries=true := by
  apply check_from_cache sample ((8,54),12112) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 59 8 55
private theorem check7_11 : sample.check ((8,55),11776) entries=true := by
  apply check_from_cache sample ((8,55),11776) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,44),13157) entries && (sample.check ((8,45),13206) entries && (sample.check ((8,46),13242) entries && (sample.check ((8,47),13224) entries && (sample.check ((8,48),13190) entries && (sample.check ((8,49),13100) entries && (sample.check ((8,50),12991) entries && (sample.check ((8,51),12824) entries && (sample.check ((8,52),12635) entries && (sample.check ((8,53),12386) entries && (sample.check ((8,54),12112) entries && (sample.check ((8,55),11776) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N59
