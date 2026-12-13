import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols1_0 : List Nat := columnHints% 59 4 42
private theorem check1_0 : sample.check ((4,42),12058) entries=true := by
  apply check_from_cache sample ((4,42),12058) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 59 4 43
private theorem check1_1 : sample.check ((4,43),12160) entries=true := by
  apply check_from_cache sample ((4,43),12160) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 59 4 44
private theorem check1_2 : sample.check ((4,44),12254) entries=true := by
  apply check_from_cache sample ((4,44),12254) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 59 4 45
private theorem check1_3 : sample.check ((4,45),12300) entries=true := by
  apply check_from_cache sample ((4,45),12300) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 59 4 46
private theorem check1_4 : sample.check ((4,46),12335) entries=true := by
  apply check_from_cache sample ((4,46),12335) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 59 4 47
private theorem check1_5 : sample.check ((4,47),12320) entries=true := by
  apply check_from_cache sample ((4,47),12320) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 59 4 48
private theorem check1_6 : sample.check ((4,48),12291) entries=true := by
  apply check_from_cache sample ((4,48),12291) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 59 4 49
private theorem check1_7 : sample.check ((4,49),12210) entries=true := by
  apply check_from_cache sample ((4,49),12210) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 59 4 50
private theorem check1_8 : sample.check ((4,50),12112) entries=true := by
  apply check_from_cache sample ((4,50),12112) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 59 4 51
private theorem check1_9 : sample.check ((4,51),11960) entries=true := by
  apply check_from_cache sample ((4,51),11960) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 59 4 52
private theorem check1_10 : sample.check ((4,52),11788) entries=true := by
  apply check_from_cache sample ((4,52),11788) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 59 5 38
private theorem check1_11 : sample.check ((5,38),11632) entries=true := by
  apply check_from_cache sample ((5,38),11632) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,42),12058) entries && (sample.check ((4,43),12160) entries && (sample.check ((4,44),12254) entries && (sample.check ((4,45),12300) entries && (sample.check ((4,46),12335) entries && (sample.check ((4,47),12320) entries && (sample.check ((4,48),12291) entries && (sample.check ((4,49),12210) entries && (sample.check ((4,50),12112) entries && (sample.check ((4,51),11960) entries && (sample.check ((4,52),11788) entries && (sample.check ((5,38),11632) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N59
