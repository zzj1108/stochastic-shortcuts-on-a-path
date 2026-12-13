import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols13_0 : List Nat := columnHints% 30 9 26
private theorem check13_0 : sample.check ((9,26),1536) entries=true := by
  apply check_from_cache sample ((9,26),1536) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 30 9 27
private theorem check13_1 : sample.check ((9,27),1482) entries=true := by
  apply check_from_cache sample ((9,27),1482) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 30 9 28
private theorem check13_2 : sample.check ((9,28),1392) entries=true := by
  apply check_from_cache sample ((9,28),1392) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 30 9 29
private theorem check13_3 : sample.check ((9,29),1285) entries=true := by
  apply check_from_cache sample ((9,29),1285) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_4 : sample.check ((10,17),1004) entries=true := by decide +kernel
private def cols13_5 : List Nat := columnHints% 30 10 18
private theorem check13_5 : sample.check ((10,18),1136) entries=true := by
  apply check_from_cache sample ((10,18),1136) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 30 10 19
private theorem check13_6 : sample.check ((10,19),1240) entries=true := by
  apply check_from_cache sample ((10,19),1240) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 30 10 20
private theorem check13_7 : sample.check ((10,20),1340) entries=true := by
  apply check_from_cache sample ((10,20),1340) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 30 10 21
private theorem check13_8 : sample.check ((10,21),1410) entries=true := by
  apply check_from_cache sample ((10,21),1410) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 30 10 22
private theorem check13_9 : sample.check ((10,22),1473) entries=true := by
  apply check_from_cache sample ((10,22),1473) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 30 10 23
private theorem check13_10 : sample.check ((10,23),1504) entries=true := by
  apply check_from_cache sample ((10,23),1504) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 30 10 24
private theorem check13_11 : sample.check ((10,24),1525) entries=true := by
  apply check_from_cache sample ((10,24),1525) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,26),1536) entries && (sample.check ((9,27),1482) entries && (sample.check ((9,28),1392) entries && (sample.check ((9,29),1285) entries && (sample.check ((10,17),1004) entries && (sample.check ((10,18),1136) entries && (sample.check ((10,19),1240) entries && (sample.check ((10,20),1340) entries && (sample.check ((10,21),1410) entries && (sample.check ((10,22),1473) entries && (sample.check ((10,23),1504) entries && (sample.check ((10,24),1525) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N30
