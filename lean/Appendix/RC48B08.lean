import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols8_0 : List Nat := columnHints% 48 8 34
private theorem check8_0 : sample.check ((8,34),6968) entries=true := by
  apply check_from_cache sample ((8,34),6968) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 48 8 35
private theorem check8_1 : sample.check ((8,35),7046) entries=true := by
  apply check_from_cache sample ((8,35),7046) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 48 8 36
private theorem check8_2 : sample.check ((8,36),7115) entries=true := by
  apply check_from_cache sample ((8,36),7115) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 48 8 37
private theorem check8_3 : sample.check ((8,37),7140) entries=true := by
  apply check_from_cache sample ((8,37),7140) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 48 8 38
private theorem check8_4 : sample.check ((8,38),7153) entries=true := by
  apply check_from_cache sample ((8,38),7153) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 48 8 39
private theorem check8_5 : sample.check ((8,39),7120) entries=true := by
  apply check_from_cache sample ((8,39),7120) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 48 8 40
private theorem check8_6 : sample.check ((8,40),7072) entries=true := by
  apply check_from_cache sample ((8,40),7072) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 48 8 41
private theorem check8_7 : sample.check ((8,41),6976) entries=true := by
  apply check_from_cache sample ((8,41),6976) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 48 8 42
private theorem check8_8 : sample.check ((8,42),6862) entries=true := by
  apply check_from_cache sample ((8,42),6862) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 48 8 43
private theorem check8_9 : sample.check ((8,43),6698) entries=true := by
  apply check_from_cache sample ((8,43),6698) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 48 8 44
private theorem check8_10 : sample.check ((8,44),6513) entries=true := by
  apply check_from_cache sample ((8,44),6513) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 48 8 45
private theorem check8_11 : sample.check ((8,45),6276) entries=true := by
  apply check_from_cache sample ((8,45),6276) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,34),6968) entries && (sample.check ((8,35),7046) entries && (sample.check ((8,36),7115) entries && (sample.check ((8,37),7140) entries && (sample.check ((8,38),7153) entries && (sample.check ((8,39),7120) entries && (sample.check ((8,40),7072) entries && (sample.check ((8,41),6976) entries && (sample.check ((8,42),6862) entries && (sample.check ((8,43),6698) entries && (sample.check ((8,44),6513) entries && (sample.check ((8,45),6276) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N48
