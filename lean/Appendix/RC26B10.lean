import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols10_0 : List Nat := columnHints% 26 8 23
private theorem check10_0 : sample.check ((8,23),952) entries=true := by
  apply check_from_cache sample ((8,23),952) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 26 8 24
private theorem check10_1 : sample.check ((8,24),900) entries=true := by
  apply check_from_cache sample ((8,24),900) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 26 8 25
private theorem check10_2 : sample.check ((8,25),816) entries=true := by
  apply check_from_cache sample ((8,25),816) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_3 : sample.check ((9,15),635) entries=true := by decide +kernel
private def cols10_4 : List Nat := columnHints% 26 9 16
private theorem check10_4 : sample.check ((9,16),722) entries=true := by
  apply check_from_cache sample ((9,16),722) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 26 9 17
private theorem check10_5 : sample.check ((9,17),806) entries=true := by
  apply check_from_cache sample ((9,17),806) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 26 9 18
private theorem check10_6 : sample.check ((9,18),864) entries=true := by
  apply check_from_cache sample ((9,18),864) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 26 9 19
private theorem check10_7 : sample.check ((9,19),916) entries=true := by
  apply check_from_cache sample ((9,19),916) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 26 9 20
private theorem check10_8 : sample.check ((9,20),940) entries=true := by
  apply check_from_cache sample ((9,20),940) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 26 9 21
private theorem check10_9 : sample.check ((9,21),955) entries=true := by
  apply check_from_cache sample ((9,21),955) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 26 9 22
private theorem check10_10 : sample.check ((9,22),940) entries=true := by
  apply check_from_cache sample ((9,22),940) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 26 9 23
private theorem check10_11 : sample.check ((9,23),913) entries=true := by
  apply check_from_cache sample ((9,23),913) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,23),952) entries && (sample.check ((8,24),900) entries && (sample.check ((8,25),816) entries && (sample.check ((9,15),635) entries && (sample.check ((9,16),722) entries && (sample.check ((9,17),806) entries && (sample.check ((9,18),864) entries && (sample.check ((9,19),916) entries && (sample.check ((9,20),940) entries && (sample.check ((9,21),955) entries && (sample.check ((9,22),940) entries && (sample.check ((9,23),913) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N26
