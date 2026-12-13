import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols13_0 : List Nat := columnHints% 58 10 49
private theorem check13_0 : sample.check ((10,49),12540) entries=true := by
  apply check_from_cache sample ((10,49),12540) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 58 10 50
private theorem check13_1 : sample.check ((10,50),12400) entries=true := by
  apply check_from_cache sample ((10,50),12400) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 58 10 51
private theorem check13_2 : sample.check ((10,51),12200) entries=true := by
  apply check_from_cache sample ((10,51),12200) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 58 10 52
private theorem check13_3 : sample.check ((10,52),11976) entries=true := by
  apply check_from_cache sample ((10,52),11976) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 58 10 53
private theorem check13_4 : sample.check ((10,53),11690) entries=true := by
  apply check_from_cache sample ((10,53),11690) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 58 10 54
private theorem check13_5 : sample.check ((10,54),11377) entries=true := by
  apply check_from_cache sample ((10,54),11377) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 58 10 55
private theorem check13_6 : sample.check ((10,55),11000) entries=true := by
  apply check_from_cache sample ((10,55),11000) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 58 11 35
private theorem check13_7 : sample.check ((11,35),10968) entries=true := by
  apply check_from_cache sample ((11,35),10968) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 58 11 36
private theorem check13_8 : sample.check ((11,36),11264) entries=true := by
  apply check_from_cache sample ((11,36),11264) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 58 11 37
private theorem check13_9 : sample.check ((11,37),11558) entries=true := by
  apply check_from_cache sample ((11,37),11558) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 58 11 38
private theorem check13_10 : sample.check ((11,38),11804) entries=true := by
  apply check_from_cache sample ((11,38),11804) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 58 11 39
private theorem check13_11 : sample.check ((11,39),12045) entries=true := by
  apply check_from_cache sample ((11,39),12045) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,49),12540) entries && (sample.check ((10,50),12400) entries && (sample.check ((10,51),12200) entries && (sample.check ((10,52),11976) entries && (sample.check ((10,53),11690) entries && (sample.check ((10,54),11377) entries && (sample.check ((10,55),11000) entries && (sample.check ((11,35),10968) entries && (sample.check ((11,36),11264) entries && (sample.check ((11,37),11558) entries && (sample.check ((11,38),11804) entries && (sample.check ((11,39),12045) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N58
