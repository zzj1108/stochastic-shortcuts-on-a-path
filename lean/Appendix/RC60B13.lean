import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols13_0 : List Nat := columnHints% 60 12 41
private theorem check13_0 : sample.check ((12,41),13468) entries=true := by
  apply check_from_cache sample ((12,41),13468) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 60 12 42
private theorem check13_1 : sample.check ((12,42),13681) entries=true := by
  apply check_from_cache sample ((12,42),13681) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 60 12 43
private theorem check13_2 : sample.check ((12,43),13840) entries=true := by
  apply check_from_cache sample ((12,43),13840) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 60 12 44
private theorem check13_3 : sample.check ((12,44),13988) entries=true := by
  apply check_from_cache sample ((12,44),13988) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 60 12 45
private theorem check13_4 : sample.check ((12,45),14080) entries=true := by
  apply check_from_cache sample ((12,45),14080) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 60 12 46
private theorem check13_5 : sample.check ((12,46),14158) entries=true := by
  apply check_from_cache sample ((12,46),14158) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 60 12 47
private theorem check13_6 : sample.check ((12,47),14178) entries=true := by
  apply check_from_cache sample ((12,47),14178) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 60 12 48
private theorem check13_7 : sample.check ((12,48),14181) entries=true := by
  apply check_from_cache sample ((12,48),14181) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 60 12 49
private theorem check13_8 : sample.check ((12,49),14124) entries=true := by
  apply check_from_cache sample ((12,49),14124) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 60 12 50
private theorem check13_9 : sample.check ((12,50),14047) entries=true := by
  apply check_from_cache sample ((12,50),14047) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 60 12 51
private theorem check13_10 : sample.check ((12,51),13908) entries=true := by
  apply check_from_cache sample ((12,51),13908) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 60 12 52
private theorem check13_11 : sample.check ((12,52),13746) entries=true := by
  apply check_from_cache sample ((12,52),13746) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,41),13468) entries && (sample.check ((12,42),13681) entries && (sample.check ((12,43),13840) entries && (sample.check ((12,44),13988) entries && (sample.check ((12,45),14080) entries && (sample.check ((12,46),14158) entries && (sample.check ((12,47),14178) entries && (sample.check ((12,48),14181) entries && (sample.check ((12,49),14124) entries && (sample.check ((12,50),14047) entries && (sample.check ((12,51),13908) entries && (sample.check ((12,52),13746) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N60
