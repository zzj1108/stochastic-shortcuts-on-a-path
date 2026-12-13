import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols0_0 : List Nat := columnHints% 57 2 43
private theorem check0_0 : sample.check ((2,43),10420) entries=true := by
  apply check_from_cache sample ((2,43),10420) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 57 2 44
private theorem check0_1 : sample.check ((2,44),10469) entries=true := by
  apply check_from_cache sample ((2,44),10469) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 57 2 45
private theorem check0_2 : sample.check ((2,45),10472) entries=true := by
  apply check_from_cache sample ((2,45),10472) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 57 2 46
private theorem check0_3 : sample.check ((2,46),10463) entries=true := by
  apply check_from_cache sample ((2,46),10463) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 57 2 47
private theorem check0_4 : sample.check ((2,47),10406) entries=true := by
  apply check_from_cache sample ((2,47),10406) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 57 3 40
private theorem check0_5 : sample.check ((3,40),10506) entries=true := by
  apply check_from_cache sample ((3,40),10506) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 57 3 41
private theorem check0_6 : sample.check ((3,41),10633) entries=true := by
  apply check_from_cache sample ((3,41),10633) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 57 3 42
private theorem check0_7 : sample.check ((3,42),10716) entries=true := by
  apply check_from_cache sample ((3,42),10716) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 57 3 43
private theorem check0_8 : sample.check ((3,43),10791) entries=true := by
  apply check_from_cache sample ((3,43),10791) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 57 3 44
private theorem check0_9 : sample.check ((3,44),10820) entries=true := by
  apply check_from_cache sample ((3,44),10820) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 57 3 45
private theorem check0_10 : sample.check ((3,45),10838) entries=true := by
  apply check_from_cache sample ((3,45),10838) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 57 3 46
private theorem check0_11 : sample.check ((3,46),10808) entries=true := by
  apply check_from_cache sample ((3,46),10808) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,43),10420) entries && (sample.check ((2,44),10469) entries && (sample.check ((2,45),10472) entries && (sample.check ((2,46),10463) entries && (sample.check ((2,47),10406) entries && (sample.check ((3,40),10506) entries && (sample.check ((3,41),10633) entries && (sample.check ((3,42),10716) entries && (sample.check ((3,43),10791) entries && (sample.check ((3,44),10820) entries && (sample.check ((3,45),10838) entries && (sample.check ((3,46),10808) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N57
