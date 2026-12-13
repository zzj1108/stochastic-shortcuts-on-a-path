import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols0_0 : List Nat := columnHints% 25 0 13
private theorem check0_0 : sample.check ((0,13),574) entries=true := by
  apply check_from_cache sample ((0,13),574) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 25 0 14
private theorem check0_1 : sample.check ((0,14),630) entries=true := by
  apply check_from_cache sample ((0,14),630) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 25 0 15
private theorem check0_2 : sample.check ((0,15),672) entries=true := by
  apply check_from_cache sample ((0,15),672) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 25 0 16
private theorem check0_3 : sample.check ((0,16),716) entries=true := by
  apply check_from_cache sample ((0,16),716) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 25 0 17
private theorem check0_4 : sample.check ((0,17),744) entries=true := by
  apply check_from_cache sample ((0,17),744) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 25 0 18
private theorem check0_5 : sample.check ((0,18),771) entries=true := by
  apply check_from_cache sample ((0,18),771) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 25 0 19
private theorem check0_6 : sample.check ((0,19),780) entries=true := by
  apply check_from_cache sample ((0,19),780) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 25 0 20
private theorem check0_7 : sample.check ((0,20),785) entries=true := by
  apply check_from_cache sample ((0,20),785) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 25 0 21
private theorem check0_8 : sample.check ((0,21),770) entries=true := by
  apply check_from_cache sample ((0,21),770) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 25 0 22
private theorem check0_9 : sample.check ((0,22),748) entries=true := by
  apply check_from_cache sample ((0,22),748) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 25 0 23
private theorem check0_10 : sample.check ((0,23),704) entries=true := by
  apply check_from_cache sample ((0,23),704) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 25 0 24
private theorem check0_11 : sample.check ((0,24),650) entries=true := by
  apply check_from_cache sample ((0,24),650) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,13),574) entries && (sample.check ((0,14),630) entries && (sample.check ((0,15),672) entries && (sample.check ((0,16),716) entries && (sample.check ((0,17),744) entries && (sample.check ((0,18),771) entries && (sample.check ((0,19),780) entries && (sample.check ((0,20),785) entries && (sample.check ((0,21),770) entries && (sample.check ((0,22),748) entries && (sample.check ((0,23),704) entries && (sample.check ((0,24),650) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N25
