import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols19_0 : List Nat := columnHints% 49 15 39
private theorem check19_0 : sample.check ((15,39),7211) entries=true := by
  apply check_from_cache sample ((15,39),7211) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 49 15 40
private theorem check19_1 : sample.check ((15,40),7196) entries=true := by
  apply check_from_cache sample ((15,40),7196) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 49 15 41
private theorem check19_2 : sample.check ((15,41),7162) entries=true := by
  apply check_from_cache sample ((15,41),7162) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 49 15 42
private theorem check19_3 : sample.check ((15,42),7072) entries=true := by
  apply check_from_cache sample ((15,42),7072) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 49 15 43
private theorem check19_4 : sample.check ((15,43),6960) entries=true := by
  apply check_from_cache sample ((15,43),6960) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_5 : sample.check ((15,44),6790) entries=true := by decide +kernel
private theorem check19_6 : sample.check ((15,45),6595) entries=true := by decide +kernel
private theorem check19_7 : sample.check ((15,46),6340) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((16,34),6523) entries=true := by decide +kernel
private theorem check19_9 : sample.check ((16,35),6684) entries=true := by decide +kernel
private theorem check19_10 : sample.check ((16,36),6833) entries=true := by decide +kernel
private def cols19_11 : List Nat := columnHints% 49 16 37
private theorem check19_11 : sample.check ((16,37),6930) entries=true := by
  apply check_from_cache sample ((16,37),6930) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,39),7211) entries && (sample.check ((15,40),7196) entries && (sample.check ((15,41),7162) entries && (sample.check ((15,42),7072) entries && (sample.check ((15,43),6960) entries && (sample.check ((15,44),6790) entries && (sample.check ((15,45),6595) entries && (sample.check ((15,46),6340) entries && (sample.check ((16,34),6523) entries && (sample.check ((16,35),6684) entries && (sample.check ((16,36),6833) entries && (sample.check ((16,37),6930) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N49
