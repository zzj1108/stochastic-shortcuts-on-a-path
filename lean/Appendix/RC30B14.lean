import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols14_0 : List Nat := columnHints% 30 10 25
private theorem check14_0 : sample.check ((10,25),1512) entries=true := by
  apply check_from_cache sample ((10,25),1512) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 30 10 26
private theorem check14_1 : sample.check ((10,26),1486) entries=true := by
  apply check_from_cache sample ((10,26),1486) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 30 10 27
private theorem check14_2 : sample.check ((10,27),1424) entries=true := by
  apply check_from_cache sample ((10,27),1424) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 30 10 28
private theorem check14_3 : sample.check ((10,28),1346) entries=true := by
  apply check_from_cache sample ((10,28),1346) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 30 10 29
private theorem check14_4 : sample.check ((10,29),1230) entries=true := by
  apply check_from_cache sample ((10,29),1230) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_5 : sample.check ((11,18),1010) entries=true := by decide +kernel
private theorem check14_6 : sample.check ((11,19),1136) entries=true := by decide +kernel
private def cols14_7 : List Nat := columnHints% 30 11 20
private theorem check14_7 : sample.check ((11,20),1232) entries=true := by
  apply check_from_cache sample ((11,20),1232) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 30 11 21
private theorem check14_8 : sample.check ((11,21),1322) entries=true := by
  apply check_from_cache sample ((11,21),1322) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 30 11 22
private theorem check14_9 : sample.check ((11,22),1380) entries=true := by
  apply check_from_cache sample ((11,22),1380) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 30 11 23
private theorem check14_10 : sample.check ((11,23),1429) entries=true := by
  apply check_from_cache sample ((11,23),1429) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 30 11 24
private theorem check14_11 : sample.check ((11,24),1444) entries=true := by
  apply check_from_cache sample ((11,24),1444) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,25),1512) entries && (sample.check ((10,26),1486) entries && (sample.check ((10,27),1424) entries && (sample.check ((10,28),1346) entries && (sample.check ((10,29),1230) entries && (sample.check ((11,18),1010) entries && (sample.check ((11,19),1136) entries && (sample.check ((11,20),1232) entries && (sample.check ((11,21),1322) entries && (sample.check ((11,22),1380) entries && (sample.check ((11,23),1429) entries && (sample.check ((11,24),1444) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N30
