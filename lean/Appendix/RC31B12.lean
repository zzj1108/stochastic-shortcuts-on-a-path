import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols12_0 : List Nat := columnHints% 31 10 26
private theorem check12_0 : sample.check ((10,26),1700) entries=true := by
  apply check_from_cache sample ((10,26),1700) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 31 10 27
private theorem check12_1 : sample.check ((10,27),1656) entries=true := by
  apply check_from_cache sample ((10,27),1656) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 31 10 28
private theorem check12_2 : sample.check ((10,28),1597) entries=true := by
  apply check_from_cache sample ((10,28),1597) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_3 : sample.check ((10,29),1500) entries=true := by decide +kernel
private theorem check12_4 : sample.check ((10,30),1385) entries=true := by decide +kernel
private theorem check12_5 : sample.check ((11,20),1340) entries=true := by decide +kernel
private theorem check12_6 : sample.check ((11,21),1446) entries=true := by decide +kernel
private theorem check12_7 : sample.check ((11,22),1520) entries=true := by decide +kernel
private def cols12_8 : List Nat := columnHints% 31 11 23
private theorem check12_8 : sample.check ((11,23),1586) entries=true := by
  apply check_from_cache sample ((11,23),1586) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 31 11 24
private theorem check12_9 : sample.check ((11,24),1618) entries=true := by
  apply check_from_cache sample ((11,24),1618) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 31 11 25
private theorem check12_10 : sample.check ((11,25),1639) entries=true := by
  apply check_from_cache sample ((11,25),1639) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 31 11 26
private theorem check12_11 : sample.check ((11,26),1624) entries=true := by
  apply check_from_cache sample ((11,26),1624) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,26),1700) entries && (sample.check ((10,27),1656) entries && (sample.check ((10,28),1597) entries && (sample.check ((10,29),1500) entries && (sample.check ((10,30),1385) entries && (sample.check ((11,20),1340) entries && (sample.check ((11,21),1446) entries && (sample.check ((11,22),1520) entries && (sample.check ((11,23),1586) entries && (sample.check ((11,24),1618) entries && (sample.check ((11,25),1639) entries && (sample.check ((11,26),1624) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N31
