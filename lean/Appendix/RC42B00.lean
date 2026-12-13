import Appendix.RC42Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private theorem check0_0 : sample.check ((4,30),4454) entries=true := by decide +kernel
private theorem check0_1 : sample.check ((4,31),4498) entries=true := by decide +kernel
private def cols0_2 : List Nat := columnHints% 42 4 32
private theorem check0_2 : sample.check ((4,32),4535) entries=true := by
  apply check_from_cache sample ((4,32),4535) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check0_3 : sample.check ((4,33),4536) entries=true := by decide +kernel
private theorem check0_4 : sample.check ((4,34),4527) entries=true := by decide +kernel
private theorem check0_5 : sample.check ((4,35),4480) entries=true := by decide +kernel
private def cols0_6 : List Nat := columnHints% 42 5 29
private theorem check0_6 : sample.check ((5,29),4478) entries=true := by
  apply check_from_cache sample ((5,29),4478) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 42 5 30
private theorem check0_7 : sample.check ((5,30),4544) entries=true := by
  apply check_from_cache sample ((5,30),4544) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 42 5 31
private theorem check0_8 : sample.check ((5,31),4604) entries=true := by
  apply check_from_cache sample ((5,31),4604) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 42 5 32
private theorem check0_9 : sample.check ((5,32),4628) entries=true := by
  apply check_from_cache sample ((5,32),4628) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 42 5 33
private theorem check0_10 : sample.check ((5,33),4643) entries=true := by
  apply check_from_cache sample ((5,33),4643) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 42 5 34
private theorem check0_11 : sample.check ((5,34),4620) entries=true := by
  apply check_from_cache sample ((5,34),4620) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,30),4454) entries && (sample.check ((4,31),4498) entries && (sample.check ((4,32),4535) entries && (sample.check ((4,33),4536) entries && (sample.check ((4,34),4527) entries && (sample.check ((4,35),4480) entries && (sample.check ((5,29),4478) entries && (sample.check ((5,30),4544) entries && (sample.check ((5,31),4604) entries && (sample.check ((5,32),4628) entries && (sample.check ((5,33),4643) entries && (sample.check ((5,34),4620) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N42
