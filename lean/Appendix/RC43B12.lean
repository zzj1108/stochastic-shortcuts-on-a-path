import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols12_0 : List Nat := columnHints% 43 9 41
private theorem check12_0 : sample.check ((9,41),4335) entries=true := by
  apply check_from_cache sample ((9,41),4335) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_1 : sample.check ((9,42),4080) entries=true := by decide +kernel
private def cols12_2 : List Nat := columnHints% 43 10 26
private theorem check12_2 : sample.check ((10,26),4268) entries=true := by
  apply check_from_cache sample ((10,26),4268) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 43 10 27
private theorem check12_3 : sample.check ((10,27),4440) entries=true := by
  apply check_from_cache sample ((10,27),4440) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 43 10 28
private theorem check12_4 : sample.check ((10,28),4609) entries=true := by
  apply check_from_cache sample ((10,28),4609) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 43 10 29
private theorem check12_5 : sample.check ((10,29),4740) entries=true := by
  apply check_from_cache sample ((10,29),4740) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 43 10 30
private theorem check12_6 : sample.check ((10,30),4865) entries=true := by
  apply check_from_cache sample ((10,30),4865) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 43 10 31
private theorem check12_7 : sample.check ((10,31),4950) entries=true := by
  apply check_from_cache sample ((10,31),4950) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 43 10 32
private theorem check12_8 : sample.check ((10,32),5026) entries=true := by
  apply check_from_cache sample ((10,32),5026) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 43 10 33
private theorem check12_9 : sample.check ((10,33),5060) entries=true := by
  apply check_from_cache sample ((10,33),5060) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 43 10 34
private theorem check12_10 : sample.check ((10,34),5082) entries=true := by
  apply check_from_cache sample ((10,34),5082) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 43 10 35
private theorem check12_11 : sample.check ((10,35),5060) entries=true := by
  apply check_from_cache sample ((10,35),5060) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,41),4335) entries && (sample.check ((9,42),4080) entries && (sample.check ((10,26),4268) entries && (sample.check ((10,27),4440) entries && (sample.check ((10,28),4609) entries && (sample.check ((10,29),4740) entries && (sample.check ((10,30),4865) entries && (sample.check ((10,31),4950) entries && (sample.check ((10,32),5026) entries && (sample.check ((10,33),5060) entries && (sample.check ((10,34),5082) entries && (sample.check ((10,35),5060) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N43
