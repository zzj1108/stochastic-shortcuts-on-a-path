import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols20_0 : List Nat := columnHints% 50 13 40
private theorem check20_0 : sample.check ((13,40),7956) entries=true := by
  apply check_from_cache sample ((13,40),7956) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 50 13 41
private theorem check20_1 : sample.check ((13,41),7939) entries=true := by
  apply check_from_cache sample ((13,41),7939) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 50 13 42
private theorem check20_2 : sample.check ((13,42),7868) entries=true := by
  apply check_from_cache sample ((13,42),7868) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 50 13 43
private theorem check20_3 : sample.check ((13,43),7777) entries=true := by
  apply check_from_cache sample ((13,43),7777) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 50 13 44
private theorem check20_4 : sample.check ((13,44),7630) entries=true := by
  apply check_from_cache sample ((13,44),7630) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_5 : List Nat := columnHints% 50 13 45
private theorem check20_5 : sample.check ((13,45),7460) entries=true := by
  apply check_from_cache sample ((13,45),7460) cols20_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_6 : List Nat := columnHints% 50 13 46
private theorem check20_6 : sample.check ((13,46),7232) entries=true := by
  apply check_from_cache sample ((13,46),7232) cols20_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_7 : List Nat := columnHints% 50 13 47
private theorem check20_7 : sample.check ((13,47),6978) entries=true := by
  apply check_from_cache sample ((13,47),6978) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_8 : sample.check ((13,48),6664) entries=true := by decide +kernel
private theorem check20_9 : sample.check ((14,31),6576) entries=true := by decide +kernel
private def cols20_10 : List Nat := columnHints% 50 14 32
private theorem check20_10 : sample.check ((14,32),6842) entries=true := by
  apply check_from_cache sample ((14,32),6842) cols20_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_11 : List Nat := columnHints% 50 14 33
private theorem check20_11 : sample.check ((14,33),7062) entries=true := by
  apply check_from_cache sample ((14,33),7062) cols20_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,40),7956) entries && (sample.check ((13,41),7939) entries && (sample.check ((13,42),7868) entries && (sample.check ((13,43),7777) entries && (sample.check ((13,44),7630) entries && (sample.check ((13,45),7460) entries && (sample.check ((13,46),7232) entries && (sample.check ((13,47),6978) entries && (sample.check ((13,48),6664) entries && (sample.check ((14,31),6576) entries && (sample.check ((14,32),6842) entries && (sample.check ((14,33),7062) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N50
