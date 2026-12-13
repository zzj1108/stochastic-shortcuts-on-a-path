import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols14_0 : List Nat := columnHints% 44 9 32
private theorem check14_0 : sample.check ((9,32),5390) entries=true := by
  apply check_from_cache sample ((9,32),5390) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 44 9 33
private theorem check14_1 : sample.check ((9,33),5456) entries=true := by
  apply check_from_cache sample ((9,33),5456) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 44 9 34
private theorem check14_2 : sample.check ((9,34),5480) entries=true := by
  apply check_from_cache sample ((9,34),5480) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 44 9 35
private theorem check14_3 : sample.check ((9,35),5492) entries=true := by
  apply check_from_cache sample ((9,35),5492) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 44 9 36
private theorem check14_4 : sample.check ((9,36),5460) entries=true := by
  apply check_from_cache sample ((9,36),5460) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 44 9 37
private theorem check14_5 : sample.check ((9,37),5413) entries=true := by
  apply check_from_cache sample ((9,37),5413) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 44 9 38
private theorem check14_6 : sample.check ((9,38),5320) entries=true := by
  apply check_from_cache sample ((9,38),5320) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 44 9 39
private theorem check14_7 : sample.check ((9,39),5209) entries=true := by
  apply check_from_cache sample ((9,39),5209) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 44 9 40
private theorem check14_8 : sample.check ((9,40),5050) entries=true := by
  apply check_from_cache sample ((9,40),5050) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 44 9 41
private theorem check14_9 : sample.check ((9,41),4870) entries=true := by
  apply check_from_cache sample ((9,41),4870) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 44 9 42
private theorem check14_10 : sample.check ((9,42),4640) entries=true := by
  apply check_from_cache sample ((9,42),4640) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 44 9 43
private theorem check14_11 : sample.check ((9,43),4386) entries=true := by
  apply check_from_cache sample ((9,43),4386) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,32),5390) entries && (sample.check ((9,33),5456) entries && (sample.check ((9,34),5480) entries && (sample.check ((9,35),5492) entries && (sample.check ((9,36),5460) entries && (sample.check ((9,37),5413) entries && (sample.check ((9,38),5320) entries && (sample.check ((9,39),5209) entries && (sample.check ((9,40),5050) entries && (sample.check ((9,41),4870) entries && (sample.check ((9,42),4640) entries && (sample.check ((9,43),4386) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N44
