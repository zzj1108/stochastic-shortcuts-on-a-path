import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols8_0 : List Nat := columnHints% 60 9 41
private theorem check8_0 : sample.check ((9,41),13430) entries=true := by
  apply check_from_cache sample ((9,41),13430) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 60 9 42
private theorem check8_1 : sample.check ((9,42),13600) entries=true := by
  apply check_from_cache sample ((9,42),13600) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 60 9 43
private theorem check8_2 : sample.check ((9,43),13762) entries=true := by
  apply check_from_cache sample ((9,43),13762) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 60 9 44
private theorem check8_3 : sample.check ((9,44),13872) entries=true := by
  apply check_from_cache sample ((9,44),13872) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 60 9 45
private theorem check8_4 : sample.check ((9,45),13971) entries=true := by
  apply check_from_cache sample ((9,45),13971) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 60 9 46
private theorem check8_5 : sample.check ((9,46),14016) entries=true := by
  apply check_from_cache sample ((9,46),14016) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 60 9 47
private theorem check8_6 : sample.check ((9,47),14047) entries=true := by
  apply check_from_cache sample ((9,47),14047) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 60 9 48
private theorem check8_7 : sample.check ((9,48),14022) entries=true := by
  apply check_from_cache sample ((9,48),14022) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 60 9 49
private theorem check8_8 : sample.check ((9,49),13980) entries=true := by
  apply check_from_cache sample ((9,49),13980) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 60 9 50
private theorem check8_9 : sample.check ((9,50),13880) entries=true := by
  apply check_from_cache sample ((9,50),13880) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 60 9 51
private theorem check8_10 : sample.check ((9,51),13760) entries=true := by
  apply check_from_cache sample ((9,51),13760) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 60 9 52
private theorem check8_11 : sample.check ((9,52),13580) entries=true := by
  apply check_from_cache sample ((9,52),13580) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,41),13430) entries && (sample.check ((9,42),13600) entries && (sample.check ((9,43),13762) entries && (sample.check ((9,44),13872) entries && (sample.check ((9,45),13971) entries && (sample.check ((9,46),14016) entries && (sample.check ((9,47),14047) entries && (sample.check ((9,48),14022) entries && (sample.check ((9,49),13980) entries && (sample.check ((9,50),13880) entries && (sample.check ((9,51),13760) entries && (sample.check ((9,52),13580) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N60
