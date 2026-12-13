import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols11_0 : List Nat := columnHints% 44 7 36
private theorem check11_0 : sample.check ((7,36),5432) entries=true := by
  apply check_from_cache sample ((7,36),5432) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 44 7 37
private theorem check11_1 : sample.check ((7,37),5383) entries=true := by
  apply check_from_cache sample ((7,37),5383) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 44 7 38
private theorem check11_2 : sample.check ((7,38),5290) entries=true := by
  apply check_from_cache sample ((7,38),5290) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 44 7 39
private theorem check11_3 : sample.check ((7,39),5180) entries=true := by
  apply check_from_cache sample ((7,39),5180) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 44 7 40
private theorem check11_4 : sample.check ((7,40),5024) entries=true := by
  apply check_from_cache sample ((7,40),5024) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 44 7 41
private theorem check11_5 : sample.check ((7,41),4848) entries=true := by
  apply check_from_cache sample ((7,41),4848) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 44 7 42
private theorem check11_6 : sample.check ((7,42),4624) entries=true := by
  apply check_from_cache sample ((7,42),4624) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 44 7 43
private theorem check11_7 : sample.check ((7,43),4377) entries=true := by
  apply check_from_cache sample ((7,43),4377) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 44 8 24
private theorem check11_8 : sample.check ((8,24),4212) entries=true := by
  apply check_from_cache sample ((8,24),4212) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 44 8 25
private theorem check11_9 : sample.check ((8,25),4416) entries=true := by
  apply check_from_cache sample ((8,25),4416) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 44 8 26
private theorem check11_10 : sample.check ((8,26),4622) entries=true := by
  apply check_from_cache sample ((8,26),4622) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 44 8 27
private theorem check11_11 : sample.check ((8,27),4794) entries=true := by
  apply check_from_cache sample ((8,27),4794) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,36),5432) entries && (sample.check ((7,37),5383) entries && (sample.check ((7,38),5290) entries && (sample.check ((7,39),5180) entries && (sample.check ((7,40),5024) entries && (sample.check ((7,41),4848) entries && (sample.check ((7,42),4624) entries && (sample.check ((7,43),4377) entries && (sample.check ((8,24),4212) entries && (sample.check ((8,25),4416) entries && (sample.check ((8,26),4622) entries && (sample.check ((8,27),4794) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N44
