import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols10_0 : List Nat := columnHints% 41 8 32
private theorem check10_0 : sample.check ((8,32),4426) entries=true := by
  apply check_from_cache sample ((8,32),4426) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 41 8 33
private theorem check10_1 : sample.check ((8,33),4412) entries=true := by
  apply check_from_cache sample ((8,33),4412) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 41 8 34
private theorem check10_2 : sample.check ((8,34),4385) entries=true := by
  apply check_from_cache sample ((8,34),4385) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 41 8 35
private theorem check10_3 : sample.check ((8,35),4316) entries=true := by
  apply check_from_cache sample ((8,35),4316) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 41 8 36
private theorem check10_4 : sample.check ((8,36),4231) entries=true := by
  apply check_from_cache sample ((8,36),4231) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 41 8 37
private theorem check10_5 : sample.check ((8,37),4102) entries=true := by
  apply check_from_cache sample ((8,37),4102) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 41 8 38
private theorem check10_6 : sample.check ((8,38),3954) entries=true := by
  apply check_from_cache sample ((8,38),3954) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 41 8 39
private theorem check10_7 : sample.check ((8,39),3760) entries=true := by
  apply check_from_cache sample ((8,39),3760) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 41 8 40
private theorem check10_8 : sample.check ((8,40),3544) entries=true := by
  apply check_from_cache sample ((8,40),3544) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 41 9 24
private theorem check10_9 : sample.check ((9,24),3584) entries=true := by
  apply check_from_cache sample ((9,24),3584) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 41 9 25
private theorem check10_10 : sample.check ((9,25),3765) entries=true := by
  apply check_from_cache sample ((9,25),3765) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 41 9 26
private theorem check10_11 : sample.check ((9,26),3912) entries=true := by
  apply check_from_cache sample ((9,26),3912) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,32),4426) entries && (sample.check ((8,33),4412) entries && (sample.check ((8,34),4385) entries && (sample.check ((8,35),4316) entries && (sample.check ((8,36),4231) entries && (sample.check ((8,37),4102) entries && (sample.check ((8,38),3954) entries && (sample.check ((8,39),3760) entries && (sample.check ((8,40),3544) entries && (sample.check ((9,24),3584) entries && (sample.check ((9,25),3765) entries && (sample.check ((9,26),3912) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N41
