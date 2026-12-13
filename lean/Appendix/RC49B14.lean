import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols14_0 : List Nat := columnHints% 49 11 42
private theorem check14_0 : sample.check ((11,42),7420) entries=true := by
  apply check_from_cache sample ((11,42),7420) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 49 11 43
private theorem check14_1 : sample.check ((11,43),7297) entries=true := by
  apply check_from_cache sample ((11,43),7297) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 49 11 44
private theorem check14_2 : sample.check ((11,44),7120) entries=true := by
  apply check_from_cache sample ((11,44),7120) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 49 11 45
private theorem check14_3 : sample.check ((11,45),6920) entries=true := by
  apply check_from_cache sample ((11,45),6920) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 49 11 46
private theorem check14_4 : sample.check ((11,46),6664) entries=true := by
  apply check_from_cache sample ((11,46),6664) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_5 : sample.check ((11,47),6382) entries=true := by decide +kernel
private theorem check14_6 : sample.check ((12,30),6387) entries=true := by decide +kernel
private def cols14_7 : List Nat := columnHints% 49 12 31
private theorem check14_7 : sample.check ((12,31),6612) entries=true := by
  apply check_from_cache sample ((12,31),6612) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 49 12 32
private theorem check14_8 : sample.check ((12,32),6833) entries=true := by
  apply check_from_cache sample ((12,32),6833) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 49 12 33
private theorem check14_9 : sample.check ((12,33),7010) entries=true := by
  apply check_from_cache sample ((12,33),7010) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 49 12 34
private theorem check14_10 : sample.check ((12,34),7180) entries=true := by
  apply check_from_cache sample ((12,34),7180) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 49 12 35
private theorem check14_11 : sample.check ((12,35),7304) entries=true := by
  apply check_from_cache sample ((12,35),7304) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,42),7420) entries && (sample.check ((11,43),7297) entries && (sample.check ((11,44),7120) entries && (sample.check ((11,45),6920) entries && (sample.check ((11,46),6664) entries && (sample.check ((11,47),6382) entries && (sample.check ((12,30),6387) entries && (sample.check ((12,31),6612) entries && (sample.check ((12,32),6833) entries && (sample.check ((12,33),7010) entries && (sample.check ((12,34),7180) entries && (sample.check ((12,35),7304) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N49
