import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols23_0 : List Nat := columnHints% 58 16 47
private theorem check23_0 : sample.check ((16,47),12400) entries=true := by
  apply check_from_cache sample ((16,47),12400) cols23_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_1 : List Nat := columnHints% 58 16 48
private theorem check23_1 : sample.check ((16,48),12360) entries=true := by
  apply check_from_cache sample ((16,48),12360) cols23_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_2 : List Nat := columnHints% 58 16 49
private theorem check23_2 : sample.check ((16,49),12256) entries=true := by
  apply check_from_cache sample ((16,49),12256) cols23_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_3 : List Nat := columnHints% 58 16 50
private theorem check23_3 : sample.check ((16,50),12128) entries=true := by
  apply check_from_cache sample ((16,50),12128) cols23_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_4 : List Nat := columnHints% 58 16 51
private theorem check23_4 : sample.check ((16,51),11934) entries=true := by
  apply check_from_cache sample ((16,51),11934) cols23_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_5 : List Nat := columnHints% 58 16 52
private theorem check23_5 : sample.check ((16,52),11713) entries=true := by
  apply check_from_cache sample ((16,52),11713) cols23_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_6 : List Nat := columnHints% 58 16 53
private theorem check23_6 : sample.check ((16,53),11424) entries=true := by
  apply check_from_cache sample ((16,53),11424) cols23_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check23_7 : sample.check ((16,54),11105) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((16,55),10716) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((17,38),10860) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((17,39),11167) entries=true := by decide +kernel
private def cols23_11 : List Nat := columnHints% 58 17 40
private theorem check23_11 : sample.check ((17,40),11418) entries=true := by
  apply check_from_cache sample ((17,40),11418) cols23_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,47),12400) entries && (sample.check ((16,48),12360) entries && (sample.check ((16,49),12256) entries && (sample.check ((16,50),12128) entries && (sample.check ((16,51),11934) entries && (sample.check ((16,52),11713) entries && (sample.check ((16,53),11424) entries && (sample.check ((16,54),11105) entries && (sample.check ((16,55),10716) entries && (sample.check ((17,38),10860) entries && (sample.check ((17,39),11167) entries && (sample.check ((17,40),11418) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N58
