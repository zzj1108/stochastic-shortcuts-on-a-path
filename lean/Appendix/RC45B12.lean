import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols12_0 : List Nat := columnHints% 45 13 35
private theorem check12_0 : sample.check ((13,35),5625) entries=true := by
  apply check_from_cache sample ((13,35),5625) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 45 13 36
private theorem check12_1 : sample.check ((13,36),5632) entries=true := by
  apply check_from_cache sample ((13,36),5632) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 45 13 37
private theorem check12_2 : sample.check ((13,37),5623) entries=true := by
  apply check_from_cache sample ((13,37),5623) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 45 13 38
private theorem check12_3 : sample.check ((13,38),5564) entries=true := by
  apply check_from_cache sample ((13,38),5564) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 45 13 39
private theorem check12_4 : sample.check ((13,39),5486) entries=true := by
  apply check_from_cache sample ((13,39),5486) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_5 : sample.check ((13,40),5356) entries=true := by decide +kernel
private theorem check12_6 : sample.check ((13,41),5204) entries=true := by decide +kernel
private theorem check12_7 : sample.check ((14,32),5247) entries=true := by decide +kernel
private theorem check12_8 : sample.check ((14,33),5352) entries=true := by decide +kernel
private theorem check12_9 : sample.check ((14,34),5445) entries=true := by decide +kernel
private def cols12_10 : List Nat := columnHints% 45 14 35
private theorem check12_10 : sample.check ((14,35),5490) entries=true := by
  apply check_from_cache sample ((14,35),5490) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 45 14 36
private theorem check12_11 : sample.check ((14,36),5520) entries=true := by
  apply check_from_cache sample ((14,36),5520) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,35),5625) entries && (sample.check ((13,36),5632) entries && (sample.check ((13,37),5623) entries && (sample.check ((13,38),5564) entries && (sample.check ((13,39),5486) entries && (sample.check ((13,40),5356) entries && (sample.check ((13,41),5204) entries && (sample.check ((14,32),5247) entries && (sample.check ((14,33),5352) entries && (sample.check ((14,34),5445) entries && (sample.check ((14,35),5490) entries && (sample.check ((14,36),5520) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N45
