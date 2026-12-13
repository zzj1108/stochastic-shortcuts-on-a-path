import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols9_0 : List Nat := columnHints% 30 6 23
private theorem check9_0 : sample.check ((6,23),1680) entries=true := by
  apply check_from_cache sample ((6,23),1680) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 30 6 24
private theorem check9_1 : sample.check ((6,24),1686) entries=true := by
  apply check_from_cache sample ((6,24),1686) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 30 6 25
private theorem check9_2 : sample.check ((6,25),1662) entries=true := by
  apply check_from_cache sample ((6,25),1662) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 30 6 26
private theorem check9_3 : sample.check ((6,26),1627) entries=true := by
  apply check_from_cache sample ((6,26),1627) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 30 6 27
private theorem check9_4 : sample.check ((6,27),1560) entries=true := by
  apply check_from_cache sample ((6,27),1560) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 30 6 28
private theorem check9_5 : sample.check ((6,28),1479) entries=true := by
  apply check_from_cache sample ((6,28),1479) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 30 6 29
private theorem check9_6 : sample.check ((6,29),1364) entries=true := by
  apply check_from_cache sample ((6,29),1364) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_7 : sample.check ((7,14),914) entries=true := by decide +kernel
private def cols9_8 : List Nat := columnHints% 30 7 15
private theorem check9_8 : sample.check ((7,15),1052) entries=true := by
  apply check_from_cache sample ((7,15),1052) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 30 7 16
private theorem check9_9 : sample.check ((7,16),1168) entries=true := by
  apply check_from_cache sample ((7,16),1168) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 30 7 17
private theorem check9_10 : sample.check ((7,17),1286) entries=true := by
  apply check_from_cache sample ((7,17),1286) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 30 7 18
private theorem check9_11 : sample.check ((7,18),1380) entries=true := by
  apply check_from_cache sample ((7,18),1380) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,23),1680) entries && (sample.check ((6,24),1686) entries && (sample.check ((6,25),1662) entries && (sample.check ((6,26),1627) entries && (sample.check ((6,27),1560) entries && (sample.check ((6,28),1479) entries && (sample.check ((6,29),1364) entries && (sample.check ((7,14),914) entries && (sample.check ((7,15),1052) entries && (sample.check ((7,16),1168) entries && (sample.check ((7,17),1286) entries && (sample.check ((7,18),1380) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N30
