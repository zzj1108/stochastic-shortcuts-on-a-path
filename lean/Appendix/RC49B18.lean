import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols18_0 : List Nat := columnHints% 49 14 41
private theorem check18_0 : sample.check ((14,41),7280) entries=true := by
  apply check_from_cache sample ((14,41),7280) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 49 14 42
private theorem check18_1 : sample.check ((14,42),7203) entries=true := by
  apply check_from_cache sample ((14,42),7203) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 49 14 43
private theorem check18_2 : sample.check ((14,43),7070) entries=true := by
  apply check_from_cache sample ((14,43),7070) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 49 14 44
private theorem check18_3 : sample.check ((14,44),6914) entries=true := by
  apply check_from_cache sample ((14,44),6914) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_4 : sample.check ((14,45),6700) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((14,46),6460) entries=true := by decide +kernel
private theorem check18_6 : sample.check ((15,33),6540) entries=true := by decide +kernel
private theorem check18_7 : sample.check ((15,34),6720) entries=true := by decide +kernel
private def cols18_8 : List Nat := columnHints% 49 15 35
private theorem check18_8 : sample.check ((15,35),6890) entries=true := by
  apply check_from_cache sample ((15,35),6890) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 49 15 36
private theorem check18_9 : sample.check ((15,36),7010) entries=true := by
  apply check_from_cache sample ((15,36),7010) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 49 15 37
private theorem check18_10 : sample.check ((15,37),7117) entries=true := by
  apply check_from_cache sample ((15,37),7117) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 49 15 38
private theorem check18_11 : sample.check ((15,38),7172) entries=true := by
  apply check_from_cache sample ((15,38),7172) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,41),7280) entries && (sample.check ((14,42),7203) entries && (sample.check ((14,43),7070) entries && (sample.check ((14,44),6914) entries && (sample.check ((14,45),6700) entries && (sample.check ((14,46),6460) entries && (sample.check ((15,33),6540) entries && (sample.check ((15,34),6720) entries && (sample.check ((15,35),6890) entries && (sample.check ((15,36),7010) entries && (sample.check ((15,37),7117) entries && (sample.check ((15,38),7172) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N49
