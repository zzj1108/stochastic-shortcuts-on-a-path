import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private def cols9_0 : List Nat := columnHints% 27 8 17
private theorem check9_0 : sample.check ((8,17),956) entries=true := by
  apply check_from_cache sample ((8,17),956) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 27 8 18
private theorem check9_1 : sample.check ((8,18),1031) entries=true := by
  apply check_from_cache sample ((8,18),1031) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 27 8 19
private theorem check9_2 : sample.check ((8,19),1080) entries=true := by
  apply check_from_cache sample ((8,19),1080) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 27 8 20
private theorem check9_3 : sample.check ((8,20),1123) entries=true := by
  apply check_from_cache sample ((8,20),1123) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 27 8 21
private theorem check9_4 : sample.check ((8,21),1138) entries=true := by
  apply check_from_cache sample ((8,21),1138) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 27 8 22
private theorem check9_5 : sample.check ((8,22),1144) entries=true := by
  apply check_from_cache sample ((8,22),1144) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 27 8 23
private theorem check9_6 : sample.check ((8,23),1120) entries=true := by
  apply check_from_cache sample ((8,23),1120) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 27 8 24
private theorem check9_7 : sample.check ((8,24),1084) entries=true := by
  apply check_from_cache sample ((8,24),1084) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 27 8 25
private theorem check9_8 : sample.check ((8,25),1016) entries=true := by
  apply check_from_cache sample ((8,25),1016) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 27 8 26
private theorem check9_9 : sample.check ((8,26),933) entries=true := by
  apply check_from_cache sample ((8,26),933) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_10 : sample.check ((9,16),788) entries=true := by decide +kernel
private theorem check9_11 : sample.check ((9,17),885) entries=true := by decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,17),956) entries && (sample.check ((8,18),1031) entries && (sample.check ((8,19),1080) entries && (sample.check ((8,20),1123) entries && (sample.check ((8,21),1138) entries && (sample.check ((8,22),1144) entries && (sample.check ((8,23),1120) entries && (sample.check ((8,24),1084) entries && (sample.check ((8,25),1016) entries && (sample.check ((8,26),933) entries && (sample.check ((9,16),788) entries && (sample.check ((9,17),885) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N27
