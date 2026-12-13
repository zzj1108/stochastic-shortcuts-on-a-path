import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols15_0 : List Nat := columnHints% 34 11 22
private theorem check15_0 : sample.check ((11,22),1940) entries=true := by
  apply check_from_cache sample ((11,22),1940) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 34 11 23
private theorem check15_1 : sample.check ((11,23),2057) entries=true := by
  apply check_from_cache sample ((11,23),2057) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 34 11 24
private theorem check15_2 : sample.check ((11,24),2140) entries=true := by
  apply check_from_cache sample ((11,24),2140) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 34 11 25
private theorem check15_3 : sample.check ((11,25),2215) entries=true := by
  apply check_from_cache sample ((11,25),2215) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 34 11 26
private theorem check15_4 : sample.check ((11,26),2254) entries=true := by
  apply check_from_cache sample ((11,26),2254) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 34 11 27
private theorem check15_5 : sample.check ((11,27),2282) entries=true := by
  apply check_from_cache sample ((11,27),2282) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 34 11 28
private theorem check15_6 : sample.check ((11,28),2272) entries=true := by
  apply check_from_cache sample ((11,28),2272) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 34 11 29
private theorem check15_7 : sample.check ((11,29),2248) entries=true := by
  apply check_from_cache sample ((11,29),2248) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 34 11 30
private theorem check15_8 : sample.check ((11,30),2184) entries=true := by
  apply check_from_cache sample ((11,30),2184) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 34 11 31
private theorem check15_9 : sample.check ((11,31),2103) entries=true := by
  apply check_from_cache sample ((11,31),2103) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 34 11 32
private theorem check15_10 : sample.check ((11,32),1980) entries=true := by
  apply check_from_cache sample ((11,32),1980) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_11 : sample.check ((11,33),1837) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,22),1940) entries && (sample.check ((11,23),2057) entries && (sample.check ((11,24),2140) entries && (sample.check ((11,25),2215) entries && (sample.check ((11,26),2254) entries && (sample.check ((11,27),2282) entries && (sample.check ((11,28),2272) entries && (sample.check ((11,29),2248) entries && (sample.check ((11,30),2184) entries && (sample.check ((11,31),2103) entries && (sample.check ((11,32),1980) entries && (sample.check ((11,33),1837) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N34
