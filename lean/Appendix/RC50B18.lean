import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols18_0 : List Nat := columnHints% 50 12 35
private theorem check18_0 : sample.check ((12,35),7700) entries=true := by
  apply check_from_cache sample ((12,35),7700) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 50 12 36
private theorem check18_1 : sample.check ((12,36),7838) entries=true := by
  apply check_from_cache sample ((12,36),7838) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 50 12 37
private theorem check18_2 : sample.check ((12,37),7928) entries=true := by
  apply check_from_cache sample ((12,37),7928) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 50 12 38
private theorem check18_3 : sample.check ((12,38),8006) entries=true := by
  apply check_from_cache sample ((12,38),8006) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 50 12 39
private theorem check18_4 : sample.check ((12,39),8034) entries=true := by
  apply check_from_cache sample ((12,39),8034) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 50 12 40
private theorem check18_5 : sample.check ((12,40),8047) entries=true := by
  apply check_from_cache sample ((12,40),8047) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 50 12 41
private theorem check18_6 : sample.check ((12,41),8008) entries=true := by
  apply check_from_cache sample ((12,41),8008) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 50 12 42
private theorem check18_7 : sample.check ((12,42),7951) entries=true := by
  apply check_from_cache sample ((12,42),7951) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 50 12 43
private theorem check18_8 : sample.check ((12,43),7840) entries=true := by
  apply check_from_cache sample ((12,43),7840) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 50 12 44
private theorem check18_9 : sample.check ((12,44),7708) entries=true := by
  apply check_from_cache sample ((12,44),7708) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 50 12 45
private theorem check18_10 : sample.check ((12,45),7520) entries=true := by
  apply check_from_cache sample ((12,45),7520) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 50 12 46
private theorem check18_11 : sample.check ((12,46),7308) entries=true := by
  apply check_from_cache sample ((12,46),7308) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,35),7700) entries && (sample.check ((12,36),7838) entries && (sample.check ((12,37),7928) entries && (sample.check ((12,38),8006) entries && (sample.check ((12,39),8034) entries && (sample.check ((12,40),8047) entries && (sample.check ((12,41),8008) entries && (sample.check ((12,42),7951) entries && (sample.check ((12,43),7840) entries && (sample.check ((12,44),7708) entries && (sample.check ((12,45),7520) entries && (sample.check ((12,46),7308) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N50
