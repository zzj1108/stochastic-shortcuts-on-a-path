import Appendix.RC21Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N21
open Cert
private def cols4_0 : List Nat := columnHints% 21 6 15
private theorem check4_0 : sample.check ((6,15),500) entries=true := by
  apply check_from_cache sample ((6,15),500) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 21 6 16
private theorem check4_1 : sample.check ((6,16),521) entries=true := by
  apply check_from_cache sample ((6,16),521) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 21 6 17
private theorem check4_2 : sample.check ((6,17),520) entries=true := by
  apply check_from_cache sample ((6,17),520) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 21 6 18
private theorem check4_3 : sample.check ((6,18),511) entries=true := by
  apply check_from_cache sample ((6,18),511) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_4 : sample.check ((6,19),478) entries=true := by decide +kernel
private theorem check4_5 : sample.check ((6,20),434) entries=true := by decide +kernel
private theorem check4_6 : sample.check ((7,15),467) entries=true := by decide +kernel
private theorem check4_7 : sample.check ((7,16),484) entries=true := by decide +kernel
private theorem check4_8 : sample.check ((7,17),494) entries=true := by decide +kernel
private theorem check4_9 : sample.check ((7,18),480) entries=true := by decide +kernel
private theorem check4_10 : sample.check ((7,19),456) entries=true := by decide +kernel
private theorem check4_11 : sample.check ((8,16),446) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,15),500) entries && (sample.check ((6,16),521) entries && (sample.check ((6,17),520) entries && (sample.check ((6,18),511) entries && (sample.check ((6,19),478) entries && (sample.check ((6,20),434) entries && (sample.check ((7,15),467) entries && (sample.check ((7,16),484) entries && (sample.check ((7,17),494) entries && (sample.check ((7,18),480) entries && (sample.check ((7,19),456) entries && (sample.check ((8,16),446) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N21
