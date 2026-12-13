import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols10_0 : List Nat := columnHints% 37 8 25
private theorem check10_0 : sample.check ((8,25),3016) entries=true := by
  apply check_from_cache sample ((8,25),3016) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 37 8 26
private theorem check10_1 : sample.check ((8,26),3103) entries=true := by
  apply check_from_cache sample ((8,26),3103) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 37 8 27
private theorem check10_2 : sample.check ((8,27),3156) entries=true := by
  apply check_from_cache sample ((8,27),3156) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 37 8 28
private theorem check10_3 : sample.check ((8,28),3201) entries=true := by
  apply check_from_cache sample ((8,28),3201) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 37 8 29
private theorem check10_4 : sample.check ((8,29),3210) entries=true := by
  apply check_from_cache sample ((8,29),3210) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 37 8 30
private theorem check10_5 : sample.check ((8,30),3208) entries=true := by
  apply check_from_cache sample ((8,30),3208) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 37 8 31
private theorem check10_6 : sample.check ((8,31),3168) entries=true := by
  apply check_from_cache sample ((8,31),3168) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 37 8 32
private theorem check10_7 : sample.check ((8,32),3114) entries=true := by
  apply check_from_cache sample ((8,32),3114) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 37 8 33
private theorem check10_8 : sample.check ((8,33),3020) entries=true := by
  apply check_from_cache sample ((8,33),3020) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 37 8 34
private theorem check10_9 : sample.check ((8,34),2909) entries=true := by
  apply check_from_cache sample ((8,34),2909) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 37 8 35
private theorem check10_10 : sample.check ((8,35),2756) entries=true := by
  apply check_from_cache sample ((8,35),2756) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 37 8 36
private theorem check10_11 : sample.check ((8,36),2583) entries=true := by
  apply check_from_cache sample ((8,36),2583) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,25),3016) entries && (sample.check ((8,26),3103) entries && (sample.check ((8,27),3156) entries && (sample.check ((8,28),3201) entries && (sample.check ((8,29),3210) entries && (sample.check ((8,30),3208) entries && (sample.check ((8,31),3168) entries && (sample.check ((8,32),3114) entries && (sample.check ((8,33),3020) entries && (sample.check ((8,34),2909) entries && (sample.check ((8,35),2756) entries && (sample.check ((8,36),2583) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N37
