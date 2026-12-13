import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols15_0 : List Nat := columnHints% 44 10 25
private theorem check15_0 : sample.check ((10,25),4256) entries=true := by
  apply check_from_cache sample ((10,25),4256) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 44 10 26
private theorem check15_1 : sample.check ((10,26),4482) entries=true := by
  apply check_from_cache sample ((10,26),4482) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 44 10 27
private theorem check15_2 : sample.check ((10,27),4672) entries=true := by
  apply check_from_cache sample ((10,27),4672) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 44 10 28
private theorem check15_3 : sample.check ((10,28),4860) entries=true := by
  apply check_from_cache sample ((10,28),4860) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 44 10 29
private theorem check15_4 : sample.check ((10,29),5010) entries=true := by
  apply check_from_cache sample ((10,29),5010) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 44 10 30
private theorem check15_5 : sample.check ((10,30),5155) entries=true := by
  apply check_from_cache sample ((10,30),5155) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 44 10 31
private theorem check15_6 : sample.check ((10,31),5260) entries=true := by
  apply check_from_cache sample ((10,31),5260) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 44 10 32
private theorem check15_7 : sample.check ((10,32),5357) entries=true := by
  apply check_from_cache sample ((10,32),5357) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 44 10 33
private theorem check15_8 : sample.check ((10,33),5412) entries=true := by
  apply check_from_cache sample ((10,33),5412) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 44 10 34
private theorem check15_9 : sample.check ((10,34),5456) entries=true := by
  apply check_from_cache sample ((10,34),5456) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 44 10 35
private theorem check15_10 : sample.check ((10,35),5456) entries=true := by
  apply check_from_cache sample ((10,35),5456) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 44 10 36
private theorem check15_11 : sample.check ((10,36),5442) entries=true := by
  apply check_from_cache sample ((10,36),5442) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,25),4256) entries && (sample.check ((10,26),4482) entries && (sample.check ((10,27),4672) entries && (sample.check ((10,28),4860) entries && (sample.check ((10,29),5010) entries && (sample.check ((10,30),5155) entries && (sample.check ((10,31),5260) entries && (sample.check ((10,32),5357) entries && (sample.check ((10,33),5412) entries && (sample.check ((10,34),5456) entries && (sample.check ((10,35),5456) entries && (sample.check ((10,36),5442) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N44
