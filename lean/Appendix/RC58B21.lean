import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols21_0 : List Nat := columnHints% 58 15 42
private theorem check21_0 : sample.check ((15,42),12220) entries=true := by
  apply check_from_cache sample ((15,42),12220) cols21_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_1 : List Nat := columnHints% 58 15 43
private theorem check21_1 : sample.check ((15,43),12369) entries=true := by
  apply check_from_cache sample ((15,43),12369) cols21_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_2 : List Nat := columnHints% 58 15 44
private theorem check21_2 : sample.check ((15,44),12460) entries=true := by
  apply check_from_cache sample ((15,44),12460) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_3 : List Nat := columnHints% 58 15 45
private theorem check21_3 : sample.check ((15,45),12535) entries=true := by
  apply check_from_cache sample ((15,45),12535) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 58 15 46
private theorem check21_4 : sample.check ((15,46),12550) entries=true := by
  apply check_from_cache sample ((15,46),12550) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 58 15 47
private theorem check21_5 : sample.check ((15,47),12546) entries=true := by
  apply check_from_cache sample ((15,47),12546) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 58 15 48
private theorem check21_6 : sample.check ((15,48),12480) entries=true := by
  apply check_from_cache sample ((15,48),12480) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 58 15 49
private theorem check21_7 : sample.check ((15,49),12392) entries=true := by
  apply check_from_cache sample ((15,49),12392) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_8 : List Nat := columnHints% 58 15 50
private theorem check21_8 : sample.check ((15,50),12240) entries=true := by
  apply check_from_cache sample ((15,50),12240) cols21_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_9 : List Nat := columnHints% 58 15 51
private theorem check21_9 : sample.check ((15,51),12063) entries=true := by
  apply check_from_cache sample ((15,51),12063) cols21_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_10 : List Nat := columnHints% 58 15 52
private theorem check21_10 : sample.check ((15,52),11820) entries=true := by
  apply check_from_cache sample ((15,52),11820) cols21_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_11 : List Nat := columnHints% 58 15 53
private theorem check21_11 : sample.check ((15,53),11549) entries=true := by
  apply check_from_cache sample ((15,53),11549) cols21_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,42),12220) entries && (sample.check ((15,43),12369) entries && (sample.check ((15,44),12460) entries && (sample.check ((15,45),12535) entries && (sample.check ((15,46),12550) entries && (sample.check ((15,47),12546) entries && (sample.check ((15,48),12480) entries && (sample.check ((15,49),12392) entries && (sample.check ((15,50),12240) entries && (sample.check ((15,51),12063) entries && (sample.check ((15,52),11820) entries && (sample.check ((15,53),11549) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N58
