import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols21_0 : List Nat := columnHints% 60 17 46
private theorem check21_0 : sample.check ((17,46),13608) entries=true := by
  apply check_from_cache sample ((17,46),13608) cols21_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_1 : List Nat := columnHints% 60 17 47
private theorem check21_1 : sample.check ((17,47),13681) entries=true := by
  apply check_from_cache sample ((17,47),13681) cols21_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_2 : List Nat := columnHints% 60 17 48
private theorem check21_2 : sample.check ((17,48),13690) entries=true := by
  apply check_from_cache sample ((17,48),13690) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_3 : List Nat := columnHints% 60 17 49
private theorem check21_3 : sample.check ((17,49),13678) entries=true := by
  apply check_from_cache sample ((17,49),13678) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 60 17 50
private theorem check21_4 : sample.check ((17,50),13600) entries=true := by
  apply check_from_cache sample ((17,50),13600) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 60 17 51
private theorem check21_5 : sample.check ((17,51),13498) entries=true := by
  apply check_from_cache sample ((17,51),13498) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 60 17 52
private theorem check21_6 : sample.check ((17,52),13328) entries=true := by
  apply check_from_cache sample ((17,52),13328) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 60 17 53
private theorem check21_7 : sample.check ((17,53),13131) entries=true := by
  apply check_from_cache sample ((17,53),13131) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check21_8 : sample.check ((17,54),12864) entries=true := by decide +kernel
private theorem check21_9 : sample.check ((17,55),12567) entries=true := by decide +kernel
private theorem check21_10 : sample.check ((18,41),12452) entries=true := by decide +kernel
private theorem check21_11 : sample.check ((18,42),12728) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,46),13608) entries && (sample.check ((17,47),13681) entries && (sample.check ((17,48),13690) entries && (sample.check ((17,49),13678) entries && (sample.check ((17,50),13600) entries && (sample.check ((17,51),13498) entries && (sample.check ((17,52),13328) entries && (sample.check ((17,53),13131) entries && (sample.check ((17,54),12864) entries && (sample.check ((17,55),12567) entries && (sample.check ((18,41),12452) entries && (sample.check ((18,42),12728) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N60
