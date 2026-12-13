import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols18_0 : List Nat := columnHints% 44 11 42
private theorem check18_0 : sample.check ((11,42),4570) entries=true := by
  apply check_from_cache sample ((11,42),4570) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 44 11 43
private theorem check18_1 : sample.check ((11,43),4312) entries=true := by
  apply check_from_cache sample ((11,43),4312) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_2 : sample.check ((12,26),4213) entries=true := by decide +kernel
private def cols18_3 : List Nat := columnHints% 44 12 27
private theorem check18_3 : sample.check ((12,27),4424) entries=true := by
  apply check_from_cache sample ((12,27),4424) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 44 12 28
private theorem check18_4 : sample.check ((12,28),4632) entries=true := by
  apply check_from_cache sample ((12,28),4632) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 44 12 29
private theorem check18_5 : sample.check ((12,29),4800) entries=true := by
  apply check_from_cache sample ((12,29),4800) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 44 12 30
private theorem check18_6 : sample.check ((12,30),4962) entries=true := by
  apply check_from_cache sample ((12,30),4962) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 44 12 31
private theorem check18_7 : sample.check ((12,31),5082) entries=true := by
  apply check_from_cache sample ((12,31),5082) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 44 12 32
private theorem check18_8 : sample.check ((12,32),5193) entries=true := by
  apply check_from_cache sample ((12,32),5193) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 44 12 33
private theorem check18_9 : sample.check ((12,33),5260) entries=true := by
  apply check_from_cache sample ((12,33),5260) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 44 12 34
private theorem check18_10 : sample.check ((12,34),5315) entries=true := by
  apply check_from_cache sample ((12,34),5315) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 44 12 35
private theorem check18_11 : sample.check ((12,35),5324) entries=true := by
  apply check_from_cache sample ((12,35),5324) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,42),4570) entries && (sample.check ((11,43),4312) entries && (sample.check ((12,26),4213) entries && (sample.check ((12,27),4424) entries && (sample.check ((12,28),4632) entries && (sample.check ((12,29),4800) entries && (sample.check ((12,30),4962) entries && (sample.check ((12,31),5082) entries && (sample.check ((12,32),5193) entries && (sample.check ((12,33),5260) entries && (sample.check ((12,34),5315) entries && (sample.check ((12,35),5324) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N44
