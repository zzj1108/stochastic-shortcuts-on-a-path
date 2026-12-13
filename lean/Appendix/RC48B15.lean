import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols15_0 : List Nat := columnHints% 48 13 35
private theorem check15_0 : sample.check ((13,35),6807) entries=true := by
  apply check_from_cache sample ((13,35),6807) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 48 13 36
private theorem check15_1 : sample.check ((13,36),6886) entries=true := by
  apply check_from_cache sample ((13,36),6886) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 48 13 37
private theorem check15_2 : sample.check ((13,37),6952) entries=true := by
  apply check_from_cache sample ((13,37),6952) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 48 13 38
private theorem check15_3 : sample.check ((13,38),6968) entries=true := by
  apply check_from_cache sample ((13,38),6968) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 48 13 39
private theorem check15_4 : sample.check ((13,39),6968) entries=true := by
  apply check_from_cache sample ((13,39),6968) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 48 13 40
private theorem check15_5 : sample.check ((13,40),6916) entries=true := by
  apply check_from_cache sample ((13,40),6916) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 48 13 41
private theorem check15_6 : sample.check ((13,41),6845) entries=true := by
  apply check_from_cache sample ((13,41),6845) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 48 13 42
private theorem check15_7 : sample.check ((13,42),6720) entries=true := by
  apply check_from_cache sample ((13,42),6720) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 48 13 43
private theorem check15_8 : sample.check ((13,43),6573) entries=true := by
  apply check_from_cache sample ((13,43),6573) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 48 13 44
private theorem check15_9 : sample.check ((13,44),6370) entries=true := by
  apply check_from_cache sample ((13,44),6370) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_10 : sample.check ((13,45),6142) entries=true := by decide +kernel
private theorem check15_11 : sample.check ((14,32),6204) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,35),6807) entries && (sample.check ((13,36),6886) entries && (sample.check ((13,37),6952) entries && (sample.check ((13,38),6968) entries && (sample.check ((13,39),6968) entries && (sample.check ((13,40),6916) entries && (sample.check ((13,41),6845) entries && (sample.check ((13,42),6720) entries && (sample.check ((13,43),6573) entries && (sample.check ((13,44),6370) entries && (sample.check ((13,45),6142) entries && (sample.check ((14,32),6204) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N48
