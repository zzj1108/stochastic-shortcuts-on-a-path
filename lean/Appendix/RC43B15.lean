import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols15_0 : List Nat := columnHints% 43 12 29
private theorem check15_0 : sample.check ((12,29),4536) entries=true := by
  apply check_from_cache sample ((12,29),4536) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 43 12 30
private theorem check15_1 : sample.check ((12,30),4677) entries=true := by
  apply check_from_cache sample ((12,30),4677) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 43 12 31
private theorem check15_2 : sample.check ((12,31),4776) entries=true := by
  apply check_from_cache sample ((12,31),4776) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 43 12 32
private theorem check15_3 : sample.check ((12,32),4865) entries=true := by
  apply check_from_cache sample ((12,32),4865) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 43 12 33
private theorem check15_4 : sample.check ((12,33),4910) entries=true := by
  apply check_from_cache sample ((12,33),4910) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 43 12 34
private theorem check15_5 : sample.check ((12,34),4942) entries=true := by
  apply check_from_cache sample ((12,34),4942) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 43 12 35
private theorem check15_6 : sample.check ((12,35),4928) entries=true := by
  apply check_from_cache sample ((12,35),4928) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 43 12 36
private theorem check15_7 : sample.check ((12,36),4898) entries=true := by
  apply check_from_cache sample ((12,36),4898) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 43 12 37
private theorem check15_8 : sample.check ((12,37),4820) entries=true := by
  apply check_from_cache sample ((12,37),4820) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 43 12 38
private theorem check15_9 : sample.check ((12,38),4723) entries=true := by
  apply check_from_cache sample ((12,38),4723) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 43 12 39
private theorem check15_10 : sample.check ((12,39),4576) entries=true := by
  apply check_from_cache sample ((12,39),4576) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 43 12 40
private theorem check15_11 : sample.check ((12,40),4407) entries=true := by
  apply check_from_cache sample ((12,40),4407) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,29),4536) entries && (sample.check ((12,30),4677) entries && (sample.check ((12,31),4776) entries && (sample.check ((12,32),4865) entries && (sample.check ((12,33),4910) entries && (sample.check ((12,34),4942) entries && (sample.check ((12,35),4928) entries && (sample.check ((12,36),4898) entries && (sample.check ((12,37),4820) entries && (sample.check ((12,38),4723) entries && (sample.check ((12,39),4576) entries && (sample.check ((12,40),4407) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N43
