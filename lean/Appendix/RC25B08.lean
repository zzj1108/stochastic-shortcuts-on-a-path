import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols8_0 : List Nat := columnHints% 25 7 19
private theorem check8_0 : sample.check ((7,19),908) entries=true := by
  apply check_from_cache sample ((7,19),908) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 25 7 20
private theorem check8_1 : sample.check ((7,20),910) entries=true := by
  apply check_from_cache sample ((7,20),910) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 25 7 21
private theorem check8_2 : sample.check ((7,21),903) entries=true := by
  apply check_from_cache sample ((7,21),903) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 25 7 22
private theorem check8_3 : sample.check ((7,22),868) entries=true := by
  apply check_from_cache sample ((7,22),868) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 25 7 23
private theorem check8_4 : sample.check ((7,23),821) entries=true := by
  apply check_from_cache sample ((7,23),821) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 25 7 24
private theorem check8_5 : sample.check ((7,24),744) entries=true := by
  apply check_from_cache sample ((7,24),744) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_6 : sample.check ((8,14),576) entries=true := by decide +kernel
private def cols8_7 : List Nat := columnHints% 25 8 15
private theorem check8_7 : sample.check ((8,15),656) entries=true := by
  apply check_from_cache sample ((8,15),656) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 25 8 16
private theorem check8_8 : sample.check ((8,16),734) entries=true := by
  apply check_from_cache sample ((8,16),734) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 25 8 17
private theorem check8_9 : sample.check ((8,17),788) entries=true := by
  apply check_from_cache sample ((8,17),788) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 25 8 18
private theorem check8_10 : sample.check ((8,18),837) entries=true := by
  apply check_from_cache sample ((8,18),837) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 25 8 19
private theorem check8_11 : sample.check ((8,19),860) entries=true := by
  apply check_from_cache sample ((8,19),860) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,19),908) entries && (sample.check ((7,20),910) entries && (sample.check ((7,21),903) entries && (sample.check ((7,22),868) entries && (sample.check ((7,23),821) entries && (sample.check ((7,24),744) entries && (sample.check ((8,14),576) entries && (sample.check ((8,15),656) entries && (sample.check ((8,16),734) entries && (sample.check ((8,17),788) entries && (sample.check ((8,18),837) entries && (sample.check ((8,19),860) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N25
