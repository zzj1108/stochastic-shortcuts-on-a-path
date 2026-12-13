import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols10_0 : List Nat := columnHints% 57 9 53
private theorem check10_0 : sample.check ((9,53),10764) entries=true := by
  apply check_from_cache sample ((9,53),10764) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 57 9 54
private theorem check10_1 : sample.check ((9,54),10406) entries=true := by
  apply check_from_cache sample ((9,54),10406) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 57 10 35
private theorem check10_2 : sample.check ((10,35),10604) entries=true := by
  apply check_from_cache sample ((10,35),10604) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 57 10 36
private theorem check10_3 : sample.check ((10,36),10889) entries=true := by
  apply check_from_cache sample ((10,36),10889) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 57 10 37
private theorem check10_4 : sample.check ((10,37),11128) entries=true := by
  apply check_from_cache sample ((10,37),11128) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 57 10 38
private theorem check10_5 : sample.check ((10,38),11363) entries=true := by
  apply check_from_cache sample ((10,38),11363) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 57 10 39
private theorem check10_6 : sample.check ((10,39),11550) entries=true := by
  apply check_from_cache sample ((10,39),11550) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 57 10 40
private theorem check10_7 : sample.check ((10,40),11730) entries=true := by
  apply check_from_cache sample ((10,40),11730) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 57 10 41
private theorem check10_8 : sample.check ((10,41),11860) entries=true := by
  apply check_from_cache sample ((10,41),11860) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 57 10 42
private theorem check10_9 : sample.check ((10,42),11980) entries=true := by
  apply check_from_cache sample ((10,42),11980) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 57 10 43
private theorem check10_10 : sample.check ((10,43),12048) entries=true := by
  apply check_from_cache sample ((10,43),12048) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 57 10 44
private theorem check10_11 : sample.check ((10,44),12103) entries=true := by
  apply check_from_cache sample ((10,44),12103) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,53),10764) entries && (sample.check ((9,54),10406) entries && (sample.check ((10,35),10604) entries && (sample.check ((10,36),10889) entries && (sample.check ((10,37),11128) entries && (sample.check ((10,38),11363) entries && (sample.check ((10,39),11550) entries && (sample.check ((10,40),11730) entries && (sample.check ((10,41),11860) entries && (sample.check ((10,42),11980) entries && (sample.check ((10,43),12048) entries && (sample.check ((10,44),12103) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N57
