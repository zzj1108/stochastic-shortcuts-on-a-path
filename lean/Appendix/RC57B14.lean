import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols14_0 : List Nat := columnHints% 57 12 41
private theorem check14_0 : sample.check ((12,41),11830) entries=true := by
  apply check_from_cache sample ((12,41),11830) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 57 12 42
private theorem check14_1 : sample.check ((12,42),11962) entries=true := by
  apply check_from_cache sample ((12,42),11962) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 57 12 43
private theorem check14_2 : sample.check ((12,43),12040) entries=true := by
  apply check_from_cache sample ((12,43),12040) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 57 12 44
private theorem check14_3 : sample.check ((12,44),12104) entries=true := by
  apply check_from_cache sample ((12,44),12104) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 57 12 45
private theorem check14_4 : sample.check ((12,45),12112) entries=true := by
  apply check_from_cache sample ((12,45),12112) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 57 12 46
private theorem check14_5 : sample.check ((12,46),12103) entries=true := by
  apply check_from_cache sample ((12,46),12103) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 57 12 47
private theorem check14_6 : sample.check ((12,47),12036) entries=true := by
  apply check_from_cache sample ((12,47),12036) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 57 12 48
private theorem check14_7 : sample.check ((12,48),11949) entries=true := by
  apply check_from_cache sample ((12,48),11949) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 57 12 49
private theorem check14_8 : sample.check ((12,49),11802) entries=true := by
  apply check_from_cache sample ((12,49),11802) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 57 12 50
private theorem check14_9 : sample.check ((12,50),11632) entries=true := by
  apply check_from_cache sample ((12,50),11632) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 57 12 51
private theorem check14_10 : sample.check ((12,51),11400) entries=true := by
  apply check_from_cache sample ((12,51),11400) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 57 12 52
private theorem check14_11 : sample.check ((12,52),11142) entries=true := by
  apply check_from_cache sample ((12,52),11142) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,41),11830) entries && (sample.check ((12,42),11962) entries && (sample.check ((12,43),12040) entries && (sample.check ((12,44),12104) entries && (sample.check ((12,45),12112) entries && (sample.check ((12,46),12103) entries && (sample.check ((12,47),12036) entries && (sample.check ((12,48),11949) entries && (sample.check ((12,49),11802) entries && (sample.check ((12,50),11632) entries && (sample.check ((12,51),11400) entries && (sample.check ((12,52),11142) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N57
