import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols14_0 : List Nat := columnHints% 54 9 52
private theorem check14_0 : sample.check ((9,52),8540) entries=true := by
  apply check_from_cache sample ((9,52),8540) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 54 10 31
private theorem check14_1 : sample.check ((10,31),8360) entries=true := by
  apply check_from_cache sample ((10,31),8360) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 54 10 32
private theorem check14_2 : sample.check ((10,32),8667) entries=true := by
  apply check_from_cache sample ((10,32),8667) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 54 10 33
private theorem check14_3 : sample.check ((10,33),8932) entries=true := by
  apply check_from_cache sample ((10,33),8932) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 54 10 34
private theorem check14_4 : sample.check ((10,34),9196) entries=true := by
  apply check_from_cache sample ((10,34),9196) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 54 10 35
private theorem check14_5 : sample.check ((10,35),9416) entries=true := by
  apply check_from_cache sample ((10,35),9416) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 54 10 36
private theorem check14_6 : sample.check ((10,36),9632) entries=true := by
  apply check_from_cache sample ((10,36),9632) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 54 10 37
private theorem check14_7 : sample.check ((10,37),9802) entries=true := by
  apply check_from_cache sample ((10,37),9802) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 54 10 38
private theorem check14_8 : sample.check ((10,38),9965) entries=true := by
  apply check_from_cache sample ((10,38),9965) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 54 10 39
private theorem check14_9 : sample.check ((10,39),10080) entries=true := by
  apply check_from_cache sample ((10,39),10080) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 54 10 40
private theorem check14_10 : sample.check ((10,40),10185) entries=true := by
  apply check_from_cache sample ((10,40),10185) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 54 10 41
private theorem check14_11 : sample.check ((10,41),10240) entries=true := by
  apply check_from_cache sample ((10,41),10240) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,52),8540) entries && (sample.check ((10,31),8360) entries && (sample.check ((10,32),8667) entries && (sample.check ((10,33),8932) entries && (sample.check ((10,34),9196) entries && (sample.check ((10,35),9416) entries && (sample.check ((10,36),9632) entries && (sample.check ((10,37),9802) entries && (sample.check ((10,38),9965) entries && (sample.check ((10,39),10080) entries && (sample.check ((10,40),10185) entries && (sample.check ((10,41),10240) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N54
