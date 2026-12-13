import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols10_0 : List Nat := columnHints% 47 8 45
private theorem check10_0 : sample.check ((8,45),5646) entries=true := by
  apply check_from_cache sample ((8,45),5646) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 47 9 28
private theorem check10_1 : sample.check ((9,28),5676) entries=true := by
  apply check_from_cache sample ((9,28),5676) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 47 9 29
private theorem check10_2 : sample.check ((9,29),5892) entries=true := by
  apply check_from_cache sample ((9,29),5892) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 47 9 30
private theorem check10_3 : sample.check ((9,30),6070) entries=true := by
  apply check_from_cache sample ((9,30),6070) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 47 9 31
private theorem check10_4 : sample.check ((9,31),6245) entries=true := by
  apply check_from_cache sample ((9,31),6245) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 47 9 32
private theorem check10_5 : sample.check ((9,32),6380) entries=true := by
  apply check_from_cache sample ((9,32),6380) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 47 9 33
private theorem check10_6 : sample.check ((9,33),6509) entries=true := by
  apply check_from_cache sample ((9,33),6509) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 47 9 34
private theorem check10_7 : sample.check ((9,34),6596) entries=true := by
  apply check_from_cache sample ((9,34),6596) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 47 9 35
private theorem check10_8 : sample.check ((9,35),6674) entries=true := by
  apply check_from_cache sample ((9,35),6674) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 47 9 36
private theorem check10_9 : sample.check ((9,36),6708) entries=true := by
  apply check_from_cache sample ((9,36),6708) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 47 9 37
private theorem check10_10 : sample.check ((9,37),6730) entries=true := by
  apply check_from_cache sample ((9,37),6730) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 47 9 38
private theorem check10_11 : sample.check ((9,38),6706) entries=true := by
  apply check_from_cache sample ((9,38),6706) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,45),5646) entries && (sample.check ((9,28),5676) entries && (sample.check ((9,29),5892) entries && (sample.check ((9,30),6070) entries && (sample.check ((9,31),6245) entries && (sample.check ((9,32),6380) entries && (sample.check ((9,33),6509) entries && (sample.check ((9,34),6596) entries && (sample.check ((9,35),6674) entries && (sample.check ((9,36),6708) entries && (sample.check ((9,37),6730) entries && (sample.check ((9,38),6706) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N47
