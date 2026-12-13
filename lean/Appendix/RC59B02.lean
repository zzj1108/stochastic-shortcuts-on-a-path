import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols2_0 : List Nat := columnHints% 59 5 39
private theorem check2_0 : sample.check ((5,39),11856) entries=true := by
  apply check_from_cache sample ((5,39),11856) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 59 5 40
private theorem check2_1 : sample.check ((5,40),12036) entries=true := by
  apply check_from_cache sample ((5,40),12036) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 59 5 41
private theorem check2_2 : sample.check ((5,41),12212) entries=true := by
  apply check_from_cache sample ((5,41),12212) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 59 5 42
private theorem check2_3 : sample.check ((5,42),12342) entries=true := by
  apply check_from_cache sample ((5,42),12342) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 59 5 43
private theorem check2_4 : sample.check ((5,43),12465) entries=true := by
  apply check_from_cache sample ((5,43),12465) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 59 5 44
private theorem check2_5 : sample.check ((5,44),12540) entries=true := by
  apply check_from_cache sample ((5,44),12540) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 59 5 45
private theorem check2_6 : sample.check ((5,45),12605) entries=true := by
  apply check_from_cache sample ((5,45),12605) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 59 5 46
private theorem check2_7 : sample.check ((5,46),12620) entries=true := by
  apply check_from_cache sample ((5,46),12620) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 59 5 47
private theorem check2_8 : sample.check ((5,47),12622) entries=true := by
  apply check_from_cache sample ((5,47),12622) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 59 5 48
private theorem check2_9 : sample.check ((5,48),12572) entries=true := by
  apply check_from_cache sample ((5,48),12572) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 59 5 49
private theorem check2_10 : sample.check ((5,49),12506) entries=true := by
  apply check_from_cache sample ((5,49),12506) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 59 5 50
private theorem check2_11 : sample.check ((5,50),12386) entries=true := by
  apply check_from_cache sample ((5,50),12386) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,39),11856) entries && (sample.check ((5,40),12036) entries && (sample.check ((5,41),12212) entries && (sample.check ((5,42),12342) entries && (sample.check ((5,43),12465) entries && (sample.check ((5,44),12540) entries && (sample.check ((5,45),12605) entries && (sample.check ((5,46),12620) entries && (sample.check ((5,47),12622) entries && (sample.check ((5,48),12572) entries && (sample.check ((5,49),12506) entries && (sample.check ((5,50),12386) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N59
