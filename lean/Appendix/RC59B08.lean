import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols8_0 : List Nat := columnHints% 59 9 36
private theorem check8_0 : sample.check ((9,36),11700) entries=true := by
  apply check_from_cache sample ((9,36),11700) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 59 9 37
private theorem check8_1 : sample.check ((9,37),11998) entries=true := by
  apply check_from_cache sample ((9,37),11998) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 59 9 38
private theorem check8_2 : sample.check ((9,38),12250) entries=true := by
  apply check_from_cache sample ((9,38),12250) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 59 9 39
private theorem check8_3 : sample.check ((9,39),12499) entries=true := by
  apply check_from_cache sample ((9,39),12499) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 59 9 40
private theorem check8_4 : sample.check ((9,40),12700) entries=true := by
  apply check_from_cache sample ((9,40),12700) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 59 9 41
private theorem check8_5 : sample.check ((9,41),12895) entries=true := by
  apply check_from_cache sample ((9,41),12895) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 59 9 42
private theorem check8_6 : sample.check ((9,42),13040) entries=true := by
  apply check_from_cache sample ((9,42),13040) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 59 9 43
private theorem check8_7 : sample.check ((9,43),13176) entries=true := by
  apply check_from_cache sample ((9,43),13176) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 59 9 44
private theorem check8_8 : sample.check ((9,44),13260) entries=true := by
  apply check_from_cache sample ((9,44),13260) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 59 9 45
private theorem check8_9 : sample.check ((9,45),13332) entries=true := by
  apply check_from_cache sample ((9,45),13332) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 59 9 46
private theorem check8_10 : sample.check ((9,46),13350) entries=true := by
  apply check_from_cache sample ((9,46),13350) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 59 9 47
private theorem check8_11 : sample.check ((9,47),13353) entries=true := by
  apply check_from_cache sample ((9,47),13353) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,36),11700) entries && (sample.check ((9,37),11998) entries && (sample.check ((9,38),12250) entries && (sample.check ((9,39),12499) entries && (sample.check ((9,40),12700) entries && (sample.check ((9,41),12895) entries && (sample.check ((9,42),13040) entries && (sample.check ((9,43),13176) entries && (sample.check ((9,44),13260) entries && (sample.check ((9,45),13332) entries && (sample.check ((9,46),13350) entries && (sample.check ((9,47),13353) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N59
