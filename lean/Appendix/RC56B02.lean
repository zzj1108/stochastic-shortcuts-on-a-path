import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private theorem check2_0 : sample.check ((7,49),10766) entries=true := by decide +kernel
private theorem check2_1 : sample.check ((8,38),10809) entries=true := by decide +kernel
private def cols2_2 : List Nat := columnHints% 56 8 39
private theorem check2_2 : sample.check ((8,39),10960) entries=true := by
  apply check_from_cache sample ((8,39),10960) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 56 8 40
private theorem check2_3 : sample.check ((8,40),11104) entries=true := by
  apply check_from_cache sample ((8,40),11104) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 56 8 41
private theorem check2_4 : sample.check ((8,41),11200) entries=true := by
  apply check_from_cache sample ((8,41),11200) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 56 8 42
private theorem check2_5 : sample.check ((8,42),11286) entries=true := by
  apply check_from_cache sample ((8,42),11286) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 56 8 43
private theorem check2_6 : sample.check ((8,43),11322) entries=true := by
  apply check_from_cache sample ((8,43),11322) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 56 8 44
private theorem check2_7 : sample.check ((8,44),11345) entries=true := by
  apply check_from_cache sample ((8,44),11345) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 56 8 45
private theorem check2_8 : sample.check ((8,45),11316) entries=true := by
  apply check_from_cache sample ((8,45),11316) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 56 8 46
private theorem check2_9 : sample.check ((8,46),11271) entries=true := by
  apply check_from_cache sample ((8,46),11271) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 56 8 47
private theorem check2_10 : sample.check ((8,47),11172) entries=true := by
  apply check_from_cache sample ((8,47),11172) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 56 8 48
private theorem check2_11 : sample.check ((8,48),11054) entries=true := by
  apply check_from_cache sample ((8,48),11054) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,49),10766) entries && (sample.check ((8,38),10809) entries && (sample.check ((8,39),10960) entries && (sample.check ((8,40),11104) entries && (sample.check ((8,41),11200) entries && (sample.check ((8,42),11286) entries && (sample.check ((8,43),11322) entries && (sample.check ((8,44),11345) entries && (sample.check ((8,45),11316) entries && (sample.check ((8,46),11271) entries && (sample.check ((8,47),11172) entries && (sample.check ((8,48),11054) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N56
