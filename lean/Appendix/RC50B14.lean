import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols14_0 : List Nat := columnHints% 50 9 49
private theorem check14_0 : sample.check ((9,49),6470) entries=true := by
  apply check_from_cache sample ((9,49),6470) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 50 10 29
private theorem check14_1 : sample.check ((10,29),6630) entries=true := by
  apply check_from_cache sample ((10,29),6630) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 50 10 30
private theorem check14_2 : sample.check ((10,30),6895) entries=true := by
  apply check_from_cache sample ((10,30),6895) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 50 10 31
private theorem check14_3 : sample.check ((10,31),7120) entries=true := by
  apply check_from_cache sample ((10,31),7120) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 50 10 32
private theorem check14_4 : sample.check ((10,32),7343) entries=true := by
  apply check_from_cache sample ((10,32),7343) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 50 10 33
private theorem check14_5 : sample.check ((10,33),7524) entries=true := by
  apply check_from_cache sample ((10,33),7524) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 50 10 34
private theorem check14_6 : sample.check ((10,34),7700) entries=true := by
  apply check_from_cache sample ((10,34),7700) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 50 10 35
private theorem check14_7 : sample.check ((10,35),7832) entries=true := by
  apply check_from_cache sample ((10,35),7832) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 50 10 36
private theorem check14_8 : sample.check ((10,36),7956) entries=true := by
  apply check_from_cache sample ((10,36),7956) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 50 10 37
private theorem check14_9 : sample.check ((10,37),8034) entries=true := by
  apply check_from_cache sample ((10,37),8034) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 50 10 38
private theorem check14_10 : sample.check ((10,38),8101) entries=true := by
  apply check_from_cache sample ((10,38),8101) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 50 10 39
private theorem check14_11 : sample.check ((10,39),8120) entries=true := by
  apply check_from_cache sample ((10,39),8120) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,49),6470) entries && (sample.check ((10,29),6630) entries && (sample.check ((10,30),6895) entries && (sample.check ((10,31),7120) entries && (sample.check ((10,32),7343) entries && (sample.check ((10,33),7524) entries && (sample.check ((10,34),7700) entries && (sample.check ((10,35),7832) entries && (sample.check ((10,36),7956) entries && (sample.check ((10,37),8034) entries && (sample.check ((10,38),8101) entries && (sample.check ((10,39),8120) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N50
