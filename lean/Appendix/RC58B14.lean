import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols14_0 : List Nat := columnHints% 58 11 40
private theorem check14_0 : sample.check ((11,40),12236) entries=true := by
  apply check_from_cache sample ((11,40),12236) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 58 11 41
private theorem check14_1 : sample.check ((11,41),12419) entries=true := by
  apply check_from_cache sample ((11,41),12419) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 58 11 42
private theorem check14_2 : sample.check ((11,42),12550) entries=true := by
  apply check_from_cache sample ((11,42),12550) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 58 11 43
private theorem check14_3 : sample.check ((11,43),12670) entries=true := by
  apply check_from_cache sample ((11,43),12670) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 58 11 44
private theorem check14_4 : sample.check ((11,44),12736) entries=true := by
  apply check_from_cache sample ((11,44),12736) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 58 11 45
private theorem check14_5 : sample.check ((11,45),12788) entries=true := by
  apply check_from_cache sample ((11,45),12788) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 58 11 46
private theorem check14_6 : sample.check ((11,46),12784) entries=true := by
  apply check_from_cache sample ((11,46),12784) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 58 11 47
private theorem check14_7 : sample.check ((11,47),12763) entries=true := by
  apply check_from_cache sample ((11,47),12763) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 58 11 48
private theorem check14_8 : sample.check ((11,48),12684) entries=true := by
  apply check_from_cache sample ((11,48),12684) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 58 11 49
private theorem check14_9 : sample.check ((11,49),12585) entries=true := by
  apply check_from_cache sample ((11,49),12585) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 58 11 50
private theorem check14_10 : sample.check ((11,50),12426) entries=true := by
  apply check_from_cache sample ((11,50),12426) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 58 11 51
private theorem check14_11 : sample.check ((11,51),12244) entries=true := by
  apply check_from_cache sample ((11,51),12244) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,40),12236) entries && (sample.check ((11,41),12419) entries && (sample.check ((11,42),12550) entries && (sample.check ((11,43),12670) entries && (sample.check ((11,44),12736) entries && (sample.check ((11,45),12788) entries && (sample.check ((11,46),12784) entries && (sample.check ((11,47),12763) entries && (sample.check ((11,48),12684) entries && (sample.check ((11,49),12585) entries && (sample.check ((11,50),12426) entries && (sample.check ((11,51),12244) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N58
