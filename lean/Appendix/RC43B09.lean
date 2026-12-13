import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols9_0 : List Nat := columnHints% 43 7 41
private theorem check9_0 : sample.check ((7,41),4328) entries=true := by
  apply check_from_cache sample ((7,41),4328) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 43 7 42
private theorem check9_1 : sample.check ((7,42),4080) entries=true := by
  apply check_from_cache sample ((7,42),4080) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 43 8 25
private theorem check9_2 : sample.check ((8,25),4216) entries=true := by
  apply check_from_cache sample ((8,25),4216) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 43 8 26
private theorem check9_3 : sample.check ((8,26),4405) entries=true := by
  apply check_from_cache sample ((8,26),4405) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 43 8 27
private theorem check9_4 : sample.check ((8,27),4560) entries=true := by
  apply check_from_cache sample ((8,27),4560) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 43 8 28
private theorem check9_5 : sample.check ((8,28),4713) entries=true := by
  apply check_from_cache sample ((8,28),4713) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 43 8 29
private theorem check9_6 : sample.check ((8,29),4830) entries=true := by
  apply check_from_cache sample ((8,29),4830) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 43 8 30
private theorem check9_7 : sample.check ((8,30),4942) entries=true := by
  apply check_from_cache sample ((8,30),4942) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 43 8 31
private theorem check9_8 : sample.check ((8,31),5016) entries=true := by
  apply check_from_cache sample ((8,31),5016) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 43 8 32
private theorem check9_9 : sample.check ((8,32),5082) entries=true := by
  apply check_from_cache sample ((8,32),5082) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 43 8 33
private theorem check9_10 : sample.check ((8,33),5108) entries=true := by
  apply check_from_cache sample ((8,33),5108) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 43 8 34
private theorem check9_11 : sample.check ((8,34),5123) entries=true := by
  apply check_from_cache sample ((8,34),5123) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,41),4328) entries && (sample.check ((7,42),4080) entries && (sample.check ((8,25),4216) entries && (sample.check ((8,26),4405) entries && (sample.check ((8,27),4560) entries && (sample.check ((8,28),4713) entries && (sample.check ((8,29),4830) entries && (sample.check ((8,30),4942) entries && (sample.check ((8,31),5016) entries && (sample.check ((8,32),5082) entries && (sample.check ((8,33),5108) entries && (sample.check ((8,34),5123) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N43
