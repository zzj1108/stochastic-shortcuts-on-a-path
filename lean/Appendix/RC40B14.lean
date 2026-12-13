import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols14_0 : List Nat := columnHints% 40 9 29
private theorem check14_0 : sample.check ((9,29),3995) entries=true := by
  apply check_from_cache sample ((9,29),3995) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 40 9 30
private theorem check14_1 : sample.check ((9,30),4040) entries=true := by
  apply check_from_cache sample ((9,30),4040) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 40 9 31
private theorem check14_2 : sample.check ((9,31),4075) entries=true := by
  apply check_from_cache sample ((9,31),4075) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 40 9 32
private theorem check14_3 : sample.check ((9,32),4070) entries=true := by
  apply check_from_cache sample ((9,32),4070) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 40 9 33
private theorem check14_4 : sample.check ((9,33),4052) entries=true := by
  apply check_from_cache sample ((9,33),4052) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 40 9 34
private theorem check14_5 : sample.check ((9,34),3992) entries=true := by
  apply check_from_cache sample ((9,34),3992) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 40 9 35
private theorem check14_6 : sample.check ((9,35),3916) entries=true := by
  apply check_from_cache sample ((9,35),3916) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 40 9 36
private theorem check14_7 : sample.check ((9,36),3796) entries=true := by
  apply check_from_cache sample ((9,36),3796) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 40 9 37
private theorem check14_8 : sample.check ((9,37),3657) entries=true := by
  apply check_from_cache sample ((9,37),3657) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 40 9 38
private theorem check14_9 : sample.check ((9,38),3472) entries=true := by
  apply check_from_cache sample ((9,38),3472) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 40 9 39
private theorem check14_10 : sample.check ((9,39),3265) entries=true := by
  apply check_from_cache sample ((9,39),3265) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_11 : sample.check ((10,22),2933) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,29),3995) entries && (sample.check ((9,30),4040) entries && (sample.check ((9,31),4075) entries && (sample.check ((9,32),4070) entries && (sample.check ((9,33),4052) entries && (sample.check ((9,34),3992) entries && (sample.check ((9,35),3916) entries && (sample.check ((9,36),3796) entries && (sample.check ((9,37),3657) entries && (sample.check ((9,38),3472) entries && (sample.check ((9,39),3265) entries && (sample.check ((10,22),2933) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N40
