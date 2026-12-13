import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols12_0 : List Nat := columnHints% 49 10 36
private theorem check12_0 : sample.check ((10,36),7537) entries=true := by
  apply check_from_cache sample ((10,36),7537) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 49 10 37
private theorem check12_1 : sample.check ((10,37),7592) entries=true := by
  apply check_from_cache sample ((10,37),7592) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 49 10 38
private theorem check12_2 : sample.check ((10,38),7635) entries=true := by
  apply check_from_cache sample ((10,38),7635) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 49 10 39
private theorem check12_3 : sample.check ((10,39),7630) entries=true := by
  apply check_from_cache sample ((10,39),7630) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 49 10 40
private theorem check12_4 : sample.check ((10,40),7610) entries=true := by
  apply check_from_cache sample ((10,40),7610) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 49 10 41
private theorem check12_5 : sample.check ((10,41),7540) entries=true := by
  apply check_from_cache sample ((10,41),7540) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 49 10 42
private theorem check12_6 : sample.check ((10,42),7452) entries=true := by
  apply check_from_cache sample ((10,42),7452) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 49 10 43
private theorem check12_7 : sample.check ((10,43),7312) entries=true := by
  apply check_from_cache sample ((10,43),7312) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 49 10 44
private theorem check12_8 : sample.check ((10,44),7151) entries=true := by
  apply check_from_cache sample ((10,44),7151) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 49 10 45
private theorem check12_9 : sample.check ((10,45),6936) entries=true := by
  apply check_from_cache sample ((10,45),6936) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 49 10 46
private theorem check12_10 : sample.check ((10,46),6697) entries=true := by
  apply check_from_cache sample ((10,46),6697) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 49 10 47
private theorem check12_11 : sample.check ((10,47),6402) entries=true := by
  apply check_from_cache sample ((10,47),6402) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,36),7537) entries && (sample.check ((10,37),7592) entries && (sample.check ((10,38),7635) entries && (sample.check ((10,39),7630) entries && (sample.check ((10,40),7610) entries && (sample.check ((10,41),7540) entries && (sample.check ((10,42),7452) entries && (sample.check ((10,43),7312) entries && (sample.check ((10,44),7151) entries && (sample.check ((10,45),6936) entries && (sample.check ((10,46),6697) entries && (sample.check ((10,47),6402) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N49
