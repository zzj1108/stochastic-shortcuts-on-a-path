import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols23_0 : List Nat := columnHints% 50 15 41
private theorem check23_0 : sample.check ((15,41),7706) entries=true := by
  apply check_from_cache sample ((15,41),7706) cols23_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_1 : List Nat := columnHints% 50 15 42
private theorem check23_1 : sample.check ((15,42),7644) entries=true := by
  apply check_from_cache sample ((15,42),7644) cols23_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_2 : List Nat := columnHints% 50 15 43
private theorem check23_2 : sample.check ((15,43),7561) entries=true := by
  apply check_from_cache sample ((15,43),7561) cols23_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_3 : List Nat := columnHints% 50 15 44
private theorem check23_3 : sample.check ((15,44),7420) entries=true := by
  apply check_from_cache sample ((15,44),7420) cols23_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_4 : List Nat := columnHints% 50 15 45
private theorem check23_4 : sample.check ((15,45),7255) entries=true := by
  apply check_from_cache sample ((15,45),7255) cols23_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_5 : List Nat := columnHints% 50 15 46
private theorem check23_5 : sample.check ((15,46),7030) entries=true := by
  apply check_from_cache sample ((15,46),7030) cols23_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check23_6 : sample.check ((15,47),6778) entries=true := by decide +kernel
private theorem check23_7 : sample.check ((15,48),6464) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((16,33),6640) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((16,34),6876) entries=true := by decide +kernel
private def cols23_10 : List Nat := columnHints% 50 16 35
private theorem check23_10 : sample.check ((16,35),7062) entries=true := by
  apply check_from_cache sample ((16,35),7062) cols23_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_11 : List Nat := columnHints% 50 16 36
private theorem check23_11 : sample.check ((16,36),7237) entries=true := by
  apply check_from_cache sample ((16,36),7237) cols23_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,41),7706) entries && (sample.check ((15,42),7644) entries && (sample.check ((15,43),7561) entries && (sample.check ((15,44),7420) entries && (sample.check ((15,45),7255) entries && (sample.check ((15,46),7030) entries && (sample.check ((15,47),6778) entries && (sample.check ((15,48),6464) entries && (sample.check ((16,33),6640) entries && (sample.check ((16,34),6876) entries && (sample.check ((16,35),7062) entries && (sample.check ((16,36),7237) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N50
