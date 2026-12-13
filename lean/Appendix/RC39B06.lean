import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols6_0 : List Nat := columnHints% 39 8 25
private theorem check6_0 : sample.check ((8,25),3416) entries=true := by
  apply check_from_cache sample ((8,25),3416) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 39 8 26
private theorem check6_1 : sample.check ((8,26),3537) entries=true := by
  apply check_from_cache sample ((8,26),3537) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 39 8 27
private theorem check6_2 : sample.check ((8,27),3624) entries=true := by
  apply check_from_cache sample ((8,27),3624) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 39 8 28
private theorem check6_3 : sample.check ((8,28),3705) entries=true := by
  apply check_from_cache sample ((8,28),3705) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 39 8 29
private theorem check6_4 : sample.check ((8,29),3750) entries=true := by
  apply check_from_cache sample ((8,29),3750) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 39 8 30
private theorem check6_5 : sample.check ((8,30),3786) entries=true := by
  apply check_from_cache sample ((8,30),3786) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 39 8 31
private theorem check6_6 : sample.check ((8,31),3784) entries=true := by
  apply check_from_cache sample ((8,31),3784) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 39 8 32
private theorem check6_7 : sample.check ((8,32),3770) entries=true := by
  apply check_from_cache sample ((8,32),3770) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 39 8 33
private theorem check6_8 : sample.check ((8,33),3716) entries=true := by
  apply check_from_cache sample ((8,33),3716) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 39 8 34
private theorem check6_9 : sample.check ((8,34),3647) entries=true := by
  apply check_from_cache sample ((8,34),3647) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 39 8 35
private theorem check6_10 : sample.check ((8,35),3536) entries=true := by
  apply check_from_cache sample ((8,35),3536) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 39 8 36
private theorem check6_11 : sample.check ((8,36),3407) entries=true := by
  apply check_from_cache sample ((8,36),3407) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,25),3416) entries && (sample.check ((8,26),3537) entries && (sample.check ((8,27),3624) entries && (sample.check ((8,28),3705) entries && (sample.check ((8,29),3750) entries && (sample.check ((8,30),3786) entries && (sample.check ((8,31),3784) entries && (sample.check ((8,32),3770) entries && (sample.check ((8,33),3716) entries && (sample.check ((8,34),3647) entries && (sample.check ((8,35),3536) entries && (sample.check ((8,36),3407) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N39
