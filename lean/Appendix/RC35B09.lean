import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols9_0 : List Nat := columnHints% 35 7 27
private theorem check9_0 : sample.check ((7,27),2716) entries=true := by
  apply check_from_cache sample ((7,27),2716) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 35 7 28
private theorem check9_1 : sample.check ((7,28),2710) entries=true := by
  apply check_from_cache sample ((7,28),2710) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 35 7 29
private theorem check9_2 : sample.check ((7,29),2693) entries=true := by
  apply check_from_cache sample ((7,29),2693) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 35 7 30
private theorem check9_3 : sample.check ((7,30),2640) entries=true := by
  apply check_from_cache sample ((7,30),2640) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 35 7 31
private theorem check9_4 : sample.check ((7,31),2573) entries=true := by
  apply check_from_cache sample ((7,31),2573) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 35 7 32
private theorem check9_5 : sample.check ((7,32),2468) entries=true := by
  apply check_from_cache sample ((7,32),2468) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 35 7 33
private theorem check9_6 : sample.check ((7,33),2346) entries=true := by
  apply check_from_cache sample ((7,33),2346) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 35 7 34
private theorem check9_7 : sample.check ((7,34),2184) entries=true := by
  apply check_from_cache sample ((7,34),2184) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 35 8 20
private theorem check9_8 : sample.check ((8,20),2115) entries=true := by
  apply check_from_cache sample ((8,20),2115) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 35 8 21
private theorem check9_9 : sample.check ((8,21),2242) entries=true := by
  apply check_from_cache sample ((8,21),2242) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 35 8 22
private theorem check9_10 : sample.check ((8,22),2368) entries=true := by
  apply check_from_cache sample ((8,22),2368) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 35 8 23
private theorem check9_11 : sample.check ((8,23),2464) entries=true := by
  apply check_from_cache sample ((8,23),2464) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,27),2716) entries && (sample.check ((7,28),2710) entries && (sample.check ((7,29),2693) entries && (sample.check ((7,30),2640) entries && (sample.check ((7,31),2573) entries && (sample.check ((7,32),2468) entries && (sample.check ((7,33),2346) entries && (sample.check ((7,34),2184) entries && (sample.check ((8,20),2115) entries && (sample.check ((8,21),2242) entries && (sample.check ((8,22),2368) entries && (sample.check ((8,23),2464) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N35
