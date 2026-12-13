import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private theorem check19_0 : sample.check ((16,39),12364) entries=true := by decide +kernel
private def cols19_1 : List Nat := columnHints% 60 16 40
private theorem check19_1 : sample.check ((16,40),12682) entries=true := by
  apply check_from_cache sample ((16,40),12682) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 60 16 41
private theorem check19_2 : sample.check ((16,41),12944) entries=true := by
  apply check_from_cache sample ((16,41),12944) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 60 16 42
private theorem check19_3 : sample.check ((16,42),13196) entries=true := by
  apply check_from_cache sample ((16,42),13196) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 60 16 43
private theorem check19_4 : sample.check ((16,43),13390) entries=true := by
  apply check_from_cache sample ((16,43),13390) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 60 16 44
private theorem check19_5 : sample.check ((16,44),13571) entries=true := by
  apply check_from_cache sample ((16,44),13571) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 60 16 45
private theorem check19_6 : sample.check ((16,45),13692) entries=true := by
  apply check_from_cache sample ((16,45),13692) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 60 16 46
private theorem check19_7 : sample.check ((16,46),13797) entries=true := by
  apply check_from_cache sample ((16,46),13797) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 60 16 47
private theorem check19_8 : sample.check ((16,47),13840) entries=true := by
  apply check_from_cache sample ((16,47),13840) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 60 16 48
private theorem check19_9 : sample.check ((16,48),13864) entries=true := by
  apply check_from_cache sample ((16,48),13864) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 60 16 49
private theorem check19_10 : sample.check ((16,49),13824) entries=true := by
  apply check_from_cache sample ((16,49),13824) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 60 16 50
private theorem check19_11 : sample.check ((16,50),13762) entries=true := by
  apply check_from_cache sample ((16,50),13762) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,39),12364) entries && (sample.check ((16,40),12682) entries && (sample.check ((16,41),12944) entries && (sample.check ((16,42),13196) entries && (sample.check ((16,43),13390) entries && (sample.check ((16,44),13571) entries && (sample.check ((16,45),13692) entries && (sample.check ((16,46),13797) entries && (sample.check ((16,47),13840) entries && (sample.check ((16,48),13864) entries && (sample.check ((16,49),13824) entries && (sample.check ((16,50),13762) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N60
