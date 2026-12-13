import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols8_0 : List Nat := columnHints% 34 5 32
private theorem check8_0 : sample.check ((5,32),2132) entries=true := by
  apply check_from_cache sample ((5,32),2132) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 34 5 33
private theorem check8_1 : sample.check ((5,33),1995) entries=true := by
  apply check_from_cache sample ((5,33),1995) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 34 6 17
private theorem check8_2 : sample.check ((6,17),1690) entries=true := by
  apply check_from_cache sample ((6,17),1690) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 34 6 18
private theorem check8_3 : sample.check ((6,18),1837) entries=true := by
  apply check_from_cache sample ((6,18),1837) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 34 6 19
private theorem check8_4 : sample.check ((6,19),1960) entries=true := by
  apply check_from_cache sample ((6,19),1960) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 34 6 20
private theorem check8_5 : sample.check ((6,20),2085) entries=true := by
  apply check_from_cache sample ((6,20),2085) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 34 6 21
private theorem check8_6 : sample.check ((6,21),2184) entries=true := by
  apply check_from_cache sample ((6,21),2184) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 34 6 22
private theorem check8_7 : sample.check ((6,22),2282) entries=true := by
  apply check_from_cache sample ((6,22),2282) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 34 6 23
private theorem check8_8 : sample.check ((6,23),2352) entries=true := by
  apply check_from_cache sample ((6,23),2352) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 34 6 24
private theorem check8_9 : sample.check ((6,24),2418) entries=true := by
  apply check_from_cache sample ((6,24),2418) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 34 6 25
private theorem check8_10 : sample.check ((6,25),2454) entries=true := by
  apply check_from_cache sample ((6,25),2454) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 34 6 26
private theorem check8_11 : sample.check ((6,26),2483) entries=true := by
  apply check_from_cache sample ((6,26),2483) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,32),2132) entries && (sample.check ((5,33),1995) entries && (sample.check ((6,17),1690) entries && (sample.check ((6,18),1837) entries && (sample.check ((6,19),1960) entries && (sample.check ((6,20),2085) entries && (sample.check ((6,21),2184) entries && (sample.check ((6,22),2282) entries && (sample.check ((6,23),2352) entries && (sample.check ((6,24),2418) entries && (sample.check ((6,25),2454) entries && (sample.check ((6,26),2483) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N34
