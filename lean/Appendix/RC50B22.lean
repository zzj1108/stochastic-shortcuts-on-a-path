import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols22_0 : List Nat := columnHints% 50 14 46
private theorem check22_0 : sample.check ((14,46),7150) entries=true := by
  apply check_from_cache sample ((14,46),7150) cols22_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_1 : List Nat := columnHints% 50 14 47
private theorem check22_1 : sample.check ((14,47),6880) entries=true := by
  apply check_from_cache sample ((14,47),6880) cols22_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check22_2 : sample.check ((14,48),6582) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((15,32),6624) entries=true := by decide +kernel
private def cols22_4 : List Nat := columnHints% 50 15 33
private theorem check22_4 : sample.check ((15,33),6876) entries=true := by
  apply check_from_cache sample ((15,33),6876) cols22_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_5 : List Nat := columnHints% 50 15 34
private theorem check22_5 : sample.check ((15,34),7080) entries=true := by
  apply check_from_cache sample ((15,34),7080) cols22_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_6 : List Nat := columnHints% 50 15 35
private theorem check22_6 : sample.check ((15,35),7275) entries=true := by
  apply check_from_cache sample ((15,35),7275) cols22_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_7 : List Nat := columnHints% 50 15 36
private theorem check22_7 : sample.check ((15,36),7420) entries=true := by
  apply check_from_cache sample ((15,36),7420) cols22_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_8 : List Nat := columnHints% 50 15 37
private theorem check22_8 : sample.check ((15,37),7553) entries=true := by
  apply check_from_cache sample ((15,37),7553) cols22_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_9 : List Nat := columnHints% 50 15 38
private theorem check22_9 : sample.check ((15,38),7634) entries=true := by
  apply check_from_cache sample ((15,38),7634) cols22_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_10 : List Nat := columnHints% 50 15 39
private theorem check22_10 : sample.check ((15,39),7700) entries=true := by
  apply check_from_cache sample ((15,39),7700) cols22_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_11 : List Nat := columnHints% 50 15 40
private theorem check22_11 : sample.check ((15,40),7712) entries=true := by
  apply check_from_cache sample ((15,40),7712) cols22_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,46),7150) entries && (sample.check ((14,47),6880) entries && (sample.check ((14,48),6582) entries && (sample.check ((15,32),6624) entries && (sample.check ((15,33),6876) entries && (sample.check ((15,34),7080) entries && (sample.check ((15,35),7275) entries && (sample.check ((15,36),7420) entries && (sample.check ((15,37),7553) entries && (sample.check ((15,38),7634) entries && (sample.check ((15,39),7700) entries && (sample.check ((15,40),7712) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N50
