import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols9_0 : List Nat := columnHints% 58 8 43
private theorem check9_0 : sample.check ((8,43),12478) entries=true := by
  apply check_from_cache sample ((8,43),12478) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 58 8 44
private theorem check9_1 : sample.check ((8,44),12553) entries=true := by
  apply check_from_cache sample ((8,44),12553) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 58 8 45
private theorem check9_2 : sample.check ((8,45),12576) entries=true := by
  apply check_from_cache sample ((8,45),12576) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 58 8 46
private theorem check9_3 : sample.check ((8,46),12585) entries=true := by
  apply check_from_cache sample ((8,46),12585) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 58 8 47
private theorem check9_4 : sample.check ((8,47),12540) entries=true := by
  apply check_from_cache sample ((8,47),12540) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 58 8 48
private theorem check9_5 : sample.check ((8,48),12478) entries=true := by
  apply check_from_cache sample ((8,48),12478) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 58 8 49
private theorem check9_6 : sample.check ((8,49),12360) entries=true := by
  apply check_from_cache sample ((8,49),12360) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 58 8 50
private theorem check9_7 : sample.check ((8,50),12222) entries=true := by
  apply check_from_cache sample ((8,50),12222) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 58 8 51
private theorem check9_8 : sample.check ((8,51),12026) entries=true := by
  apply check_from_cache sample ((8,51),12026) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 58 8 52
private theorem check9_9 : sample.check ((8,52),11807) entries=true := by
  apply check_from_cache sample ((8,52),11807) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 58 8 53
private theorem check9_10 : sample.check ((8,53),11528) entries=true := by
  apply check_from_cache sample ((8,53),11528) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 58 8 54
private theorem check9_11 : sample.check ((8,54),11223) entries=true := by
  apply check_from_cache sample ((8,54),11223) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,43),12478) entries && (sample.check ((8,44),12553) entries && (sample.check ((8,45),12576) entries && (sample.check ((8,46),12585) entries && (sample.check ((8,47),12540) entries && (sample.check ((8,48),12478) entries && (sample.check ((8,49),12360) entries && (sample.check ((8,50),12222) entries && (sample.check ((8,51),12026) entries && (sample.check ((8,52),11807) entries && (sample.check ((8,53),11528) entries && (sample.check ((8,54),11223) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N58
