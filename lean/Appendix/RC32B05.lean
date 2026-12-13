import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private def cols5_0 : List Nat := columnHints% 32 8 28
private theorem check5_0 : sample.check ((8,28),1941) entries=true := by
  apply check_from_cache sample ((8,28),1941) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_1 : sample.check ((8,29),1860) entries=true := by decide +kernel
private theorem check5_2 : sample.check ((9,22),1840) entries=true := by decide +kernel
private def cols5_3 : List Nat := columnHints% 32 9 23
private theorem check5_3 : sample.check ((9,23),1909) entries=true := by
  apply check_from_cache sample ((9,23),1909) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 32 9 24
private theorem check5_4 : sample.check ((9,24),1946) entries=true := by
  apply check_from_cache sample ((9,24),1946) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 32 9 25
private theorem check5_5 : sample.check ((9,25),1974) entries=true := by
  apply check_from_cache sample ((9,25),1974) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 32 9 26
private theorem check5_6 : sample.check ((9,26),1968) entries=true := by
  apply check_from_cache sample ((9,26),1968) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_7 : sample.check ((9,27),1950) entries=true := by decide +kernel
private theorem check5_8 : sample.check ((9,28),1896) entries=true := by decide +kernel
private theorem check5_9 : sample.check ((9,29),1827) entries=true := by decide +kernel
private theorem check5_10 : sample.check ((10,23),1828) entries=true := by decide +kernel
private theorem check5_11 : sample.check ((10,24),1883) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,28),1941) entries && (sample.check ((8,29),1860) entries && (sample.check ((9,22),1840) entries && (sample.check ((9,23),1909) entries && (sample.check ((9,24),1946) entries && (sample.check ((9,25),1974) entries && (sample.check ((9,26),1968) entries && (sample.check ((9,27),1950) entries && (sample.check ((9,28),1896) entries && (sample.check ((9,29),1827) entries && (sample.check ((10,23),1828) entries && (sample.check ((10,24),1883) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N32
