import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols5_0 : List Nat := columnHints% 37 4 31
private theorem check5_0 : sample.check ((4,31),3068) entries=true := by
  apply check_from_cache sample ((4,31),3068) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 37 4 32
private theorem check5_1 : sample.check ((4,32),3015) entries=true := by
  apply check_from_cache sample ((4,32),3015) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 37 4 33
private theorem check5_2 : sample.check ((4,33),2926) entries=true := by
  apply check_from_cache sample ((4,33),2926) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 37 4 34
private theorem check5_3 : sample.check ((4,34),2822) entries=true := by
  apply check_from_cache sample ((4,34),2822) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 37 4 35
private theorem check5_4 : sample.check ((4,35),2680) entries=true := by
  apply check_from_cache sample ((4,35),2680) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 37 4 36
private theorem check5_5 : sample.check ((4,36),2520) entries=true := by
  apply check_from_cache sample ((4,36),2520) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 37 5 20
private theorem check5_6 : sample.check ((5,20),2464) entries=true := by
  apply check_from_cache sample ((5,20),2464) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 37 5 21
private theorem check5_7 : sample.check ((5,21),2609) entries=true := by
  apply check_from_cache sample ((5,21),2609) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 37 5 22
private theorem check5_8 : sample.check ((5,22),2728) entries=true := by
  apply check_from_cache sample ((5,22),2728) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 37 5 23
private theorem check5_9 : sample.check ((5,23),2848) entries=true := by
  apply check_from_cache sample ((5,23),2848) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 37 5 24
private theorem check5_10 : sample.check ((5,24),2940) entries=true := by
  apply check_from_cache sample ((5,24),2940) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 37 5 25
private theorem check5_11 : sample.check ((5,25),3030) entries=true := by
  apply check_from_cache sample ((5,25),3030) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,31),3068) entries && (sample.check ((4,32),3015) entries && (sample.check ((4,33),2926) entries && (sample.check ((4,34),2822) entries && (sample.check ((4,35),2680) entries && (sample.check ((4,36),2520) entries && (sample.check ((5,20),2464) entries && (sample.check ((5,21),2609) entries && (sample.check ((5,22),2728) entries && (sample.check ((5,23),2848) entries && (sample.check ((5,24),2940) entries && (sample.check ((5,25),3030) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N37
