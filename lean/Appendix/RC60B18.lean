import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols18_0 : List Nat := columnHints% 60 15 45
private theorem check18_0 : sample.check ((15,45),13855) entries=true := by
  apply check_from_cache sample ((15,45),13855) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 60 15 46
private theorem check18_1 : sample.check ((15,46),13930) entries=true := by
  apply check_from_cache sample ((15,46),13930) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 60 15 47
private theorem check18_2 : sample.check ((15,47),13988) entries=true := by
  apply check_from_cache sample ((15,47),13988) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 60 15 48
private theorem check18_3 : sample.check ((15,48),13984) entries=true := by
  apply check_from_cache sample ((15,48),13984) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 60 15 49
private theorem check18_4 : sample.check ((15,49),13960) entries=true := by
  apply check_from_cache sample ((15,49),13960) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 60 15 50
private theorem check18_5 : sample.check ((15,50),13872) entries=true := by
  apply check_from_cache sample ((15,50),13872) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 60 15 51
private theorem check18_6 : sample.check ((15,51),13761) entries=true := by
  apply check_from_cache sample ((15,51),13761) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 60 15 52
private theorem check18_7 : sample.check ((15,52),13584) entries=true := by
  apply check_from_cache sample ((15,52),13584) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 60 15 53
private theorem check18_8 : sample.check ((15,53),13381) entries=true := by
  apply check_from_cache sample ((15,53),13381) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 60 15 54
private theorem check18_9 : sample.check ((15,54),13110) entries=true := by
  apply check_from_cache sample ((15,54),13110) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 60 15 55
private theorem check18_10 : sample.check ((15,55),12810) entries=true := by
  apply check_from_cache sample ((15,55),12810) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_11 : sample.check ((15,56),12440) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,45),13855) entries && (sample.check ((15,46),13930) entries && (sample.check ((15,47),13988) entries && (sample.check ((15,48),13984) entries && (sample.check ((15,49),13960) entries && (sample.check ((15,50),13872) entries && (sample.check ((15,51),13761) entries && (sample.check ((15,52),13584) entries && (sample.check ((15,53),13381) entries && (sample.check ((15,54),13110) entries && (sample.check ((15,55),12810) entries && (sample.check ((15,56),12440) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N60
