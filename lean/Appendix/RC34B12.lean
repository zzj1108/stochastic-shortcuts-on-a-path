import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols12_0 : List Nat := columnHints% 34 8 30
private theorem check12_0 : sample.check ((8,30),2341) entries=true := by
  apply check_from_cache sample ((8,30),2341) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 34 8 31
private theorem check12_1 : sample.check ((8,31),2244) entries=true := by
  apply check_from_cache sample ((8,31),2244) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 34 8 32
private theorem check12_2 : sample.check ((8,32),2130) entries=true := by
  apply check_from_cache sample ((8,32),2130) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 34 8 33
private theorem check12_3 : sample.check ((8,33),1976) entries=true := by
  apply check_from_cache sample ((8,33),1976) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 34 9 19
private theorem check12_4 : sample.check ((9,19),1764) entries=true := by
  apply check_from_cache sample ((9,19),1764) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 34 9 20
private theorem check12_5 : sample.check ((9,20),1900) entries=true := by
  apply check_from_cache sample ((9,20),1900) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 34 9 21
private theorem check12_6 : sample.check ((9,21),2035) entries=true := by
  apply check_from_cache sample ((9,21),2035) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 34 9 22
private theorem check12_7 : sample.check ((9,22),2140) entries=true := by
  apply check_from_cache sample ((9,22),2140) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 34 9 23
private theorem check12_8 : sample.check ((9,23),2241) entries=true := by
  apply check_from_cache sample ((9,23),2241) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 34 9 24
private theorem check12_9 : sample.check ((9,24),2310) entries=true := by
  apply check_from_cache sample ((9,24),2310) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 34 9 25
private theorem check12_10 : sample.check ((9,25),2372) entries=true := by
  apply check_from_cache sample ((9,25),2372) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 34 9 26
private theorem check12_11 : sample.check ((9,26),2400) entries=true := by
  apply check_from_cache sample ((9,26),2400) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,30),2341) entries && (sample.check ((8,31),2244) entries && (sample.check ((8,32),2130) entries && (sample.check ((8,33),1976) entries && (sample.check ((9,19),1764) entries && (sample.check ((9,20),1900) entries && (sample.check ((9,21),2035) entries && (sample.check ((9,22),2140) entries && (sample.check ((9,23),2241) entries && (sample.check ((9,24),2310) entries && (sample.check ((9,25),2372) entries && (sample.check ((9,26),2400) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N34
