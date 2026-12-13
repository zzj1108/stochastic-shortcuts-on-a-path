import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols18_0 : List Nat := columnHints% 59 15 40
private theorem check18_0 : sample.check ((15,40),12356) entries=true := by
  apply check_from_cache sample ((15,40),12356) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 59 15 41
private theorem check18_1 : sample.check ((15,41),12602) entries=true := by
  apply check_from_cache sample ((15,41),12602) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 59 15 42
private theorem check18_2 : sample.check ((15,42),12792) entries=true := by
  apply check_from_cache sample ((15,42),12792) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 59 15 43
private theorem check18_3 : sample.check ((15,43),12970) entries=true := by
  apply check_from_cache sample ((15,43),12970) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 59 15 44
private theorem check18_4 : sample.check ((15,44),13090) entries=true := by
  apply check_from_cache sample ((15,44),13090) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 59 15 45
private theorem check18_5 : sample.check ((15,45),13195) entries=true := by
  apply check_from_cache sample ((15,45),13195) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 59 15 46
private theorem check18_6 : sample.check ((15,46),13240) entries=true := by
  apply check_from_cache sample ((15,46),13240) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 59 15 47
private theorem check18_7 : sample.check ((15,47),13267) entries=true := by
  apply check_from_cache sample ((15,47),13267) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 59 15 48
private theorem check18_8 : sample.check ((15,48),13232) entries=true := by
  apply check_from_cache sample ((15,48),13232) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 59 15 49
private theorem check18_9 : sample.check ((15,49),13176) entries=true := by
  apply check_from_cache sample ((15,49),13176) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 59 15 50
private theorem check18_10 : sample.check ((15,50),13056) entries=true := by
  apply check_from_cache sample ((15,50),13056) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 59 15 51
private theorem check18_11 : sample.check ((15,51),12912) entries=true := by
  apply check_from_cache sample ((15,51),12912) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,40),12356) entries && (sample.check ((15,41),12602) entries && (sample.check ((15,42),12792) entries && (sample.check ((15,43),12970) entries && (sample.check ((15,44),13090) entries && (sample.check ((15,45),13195) entries && (sample.check ((15,46),13240) entries && (sample.check ((15,47),13267) entries && (sample.check ((15,48),13232) entries && (sample.check ((15,49),13176) entries && (sample.check ((15,50),13056) entries && (sample.check ((15,51),12912) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N59
