import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols12_0 : List Nat := columnHints% 30 8 28
private theorem check12_0 : sample.check ((8,28),1437) entries=true := by
  apply check_from_cache sample ((8,28),1437) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 30 8 29
private theorem check12_1 : sample.check ((8,29),1320) entries=true := by
  apply check_from_cache sample ((8,29),1320) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_2 : sample.check ((9,16),986) entries=true := by decide +kernel
private def cols12_3 : List Nat := columnHints% 30 9 17
private theorem check12_3 : sample.check ((9,17),1122) entries=true := by
  apply check_from_cache sample ((9,17),1122) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 30 9 18
private theorem check12_4 : sample.check ((9,18),1232) entries=true := by
  apply check_from_cache sample ((9,18),1232) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 30 9 19
private theorem check12_5 : sample.check ((9,19),1340) entries=true := by
  apply check_from_cache sample ((9,19),1340) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 30 9 20
private theorem check12_6 : sample.check ((9,20),1420) entries=true := by
  apply check_from_cache sample ((9,20),1420) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 30 9 21
private theorem check12_7 : sample.check ((9,21),1495) entries=true := by
  apply check_from_cache sample ((9,21),1495) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 30 9 22
private theorem check12_8 : sample.check ((9,22),1540) entries=true := by
  apply check_from_cache sample ((9,22),1540) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 30 9 23
private theorem check12_9 : sample.check ((9,23),1577) entries=true := by
  apply check_from_cache sample ((9,23),1577) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 30 9 24
private theorem check12_10 : sample.check ((9,24),1582) entries=true := by
  apply check_from_cache sample ((9,24),1582) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 30 9 25
private theorem check12_11 : sample.check ((9,25),1576) entries=true := by
  apply check_from_cache sample ((9,25),1576) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,28),1437) entries && (sample.check ((8,29),1320) entries && (sample.check ((9,16),986) entries && (sample.check ((9,17),1122) entries && (sample.check ((9,18),1232) entries && (sample.check ((9,19),1340) entries && (sample.check ((9,20),1420) entries && (sample.check ((9,21),1495) entries && (sample.check ((9,22),1540) entries && (sample.check ((9,23),1577) entries && (sample.check ((9,24),1582) entries && (sample.check ((9,25),1576) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N30
