import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols9_0 : List Nat := columnHints% 44 6 32
private theorem check9_0 : sample.check ((6,32),5342) entries=true := by
  apply check_from_cache sample ((6,32),5342) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 44 6 33
private theorem check9_1 : sample.check ((6,33),5382) entries=true := by
  apply check_from_cache sample ((6,33),5382) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 44 6 34
private theorem check9_2 : sample.check ((6,34),5413) entries=true := by
  apply check_from_cache sample ((6,34),5413) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 44 6 35
private theorem check9_3 : sample.check ((6,35),5404) entries=true := by
  apply check_from_cache sample ((6,35),5404) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 44 6 36
private theorem check9_4 : sample.check ((6,36),5383) entries=true := by
  apply check_from_cache sample ((6,36),5383) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 44 6 37
private theorem check9_5 : sample.check ((6,37),5320) entries=true := by
  apply check_from_cache sample ((6,37),5320) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 44 6 38
private theorem check9_6 : sample.check ((6,38),5242) entries=true := by
  apply check_from_cache sample ((6,38),5242) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 44 6 39
private theorem check9_7 : sample.check ((6,39),5120) entries=true := by
  apply check_from_cache sample ((6,39),5120) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 44 6 40
private theorem check9_8 : sample.check ((6,40),4980) entries=true := by
  apply check_from_cache sample ((6,40),4980) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 44 6 41
private theorem check9_9 : sample.check ((6,41),4794) entries=true := by
  apply check_from_cache sample ((6,41),4794) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 44 6 42
private theorem check9_10 : sample.check ((6,42),4587) entries=true := by
  apply check_from_cache sample ((6,42),4587) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 44 6 43
private theorem check9_11 : sample.check ((6,43),4332) entries=true := by
  apply check_from_cache sample ((6,43),4332) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,32),5342) entries && (sample.check ((6,33),5382) entries && (sample.check ((6,34),5413) entries && (sample.check ((6,35),5404) entries && (sample.check ((6,36),5383) entries && (sample.check ((6,37),5320) entries && (sample.check ((6,38),5242) entries && (sample.check ((6,39),5120) entries && (sample.check ((6,40),4980) entries && (sample.check ((6,41),4794) entries && (sample.check ((6,42),4587) entries && (sample.check ((6,43),4332) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N44
