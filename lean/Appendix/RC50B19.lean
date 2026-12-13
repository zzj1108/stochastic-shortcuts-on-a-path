import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols19_0 : List Nat := columnHints% 50 12 47
private theorem check19_0 : sample.check ((12,47),7038) entries=true := by
  apply check_from_cache sample ((12,47),7038) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 50 12 48
private theorem check19_1 : sample.check ((12,48),6741) entries=true := by
  apply check_from_cache sample ((12,48),6741) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_2 : sample.check ((13,30),6496) entries=true := by decide +kernel
private def cols19_3 : List Nat := columnHints% 50 13 31
private theorem check19_3 : sample.check ((13,31),6774) entries=true := by
  apply check_from_cache sample ((13,31),6774) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 50 13 32
private theorem check19_4 : sample.check ((13,32),7008) entries=true := by
  apply check_from_cache sample ((13,32),7008) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 50 13 33
private theorem check19_5 : sample.check ((13,33),7237) entries=true := by
  apply check_from_cache sample ((13,33),7237) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 50 13 34
private theorem check19_6 : sample.check ((13,34),7420) entries=true := by
  apply check_from_cache sample ((13,34),7420) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 50 13 35
private theorem check19_7 : sample.check ((13,35),7595) entries=true := by
  apply check_from_cache sample ((13,35),7595) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 50 13 36
private theorem check19_8 : sample.check ((13,36),7722) entries=true := by
  apply check_from_cache sample ((13,36),7722) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 50 13 37
private theorem check19_9 : sample.check ((13,37),7838) entries=true := by
  apply check_from_cache sample ((13,37),7838) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 50 13 38
private theorem check19_10 : sample.check ((13,38),7904) entries=true := by
  apply check_from_cache sample ((13,38),7904) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 50 13 39
private theorem check19_11 : sample.check ((13,39),7956) entries=true := by
  apply check_from_cache sample ((13,39),7956) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,47),7038) entries && (sample.check ((12,48),6741) entries && (sample.check ((13,30),6496) entries && (sample.check ((13,31),6774) entries && (sample.check ((13,32),7008) entries && (sample.check ((13,33),7237) entries && (sample.check ((13,34),7420) entries && (sample.check ((13,35),7595) entries && (sample.check ((13,36),7722) entries && (sample.check ((13,37),7838) entries && (sample.check ((13,38),7904) entries && (sample.check ((13,39),7956) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N50
