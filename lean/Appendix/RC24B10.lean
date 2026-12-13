import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols10_0 : List Nat := columnHints% 24 8 23
private theorem check10_0 : sample.check ((8,23),616) entries=true := by
  apply check_from_cache sample ((8,23),616) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_1 : sample.check ((9,14),440) entries=true := by decide +kernel
private def cols10_2 : List Nat := columnHints% 24 9 15
private theorem check10_2 : sample.check ((9,15),527) entries=true := by
  apply check_from_cache sample ((9,15),527) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 24 9 16
private theorem check10_3 : sample.check ((9,16),590) entries=true := by
  apply check_from_cache sample ((9,16),590) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 24 9 17
private theorem check10_4 : sample.check ((9,17),648) entries=true := by
  apply check_from_cache sample ((9,17),648) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 24 9 18
private theorem check10_5 : sample.check ((9,18),680) entries=true := by
  apply check_from_cache sample ((9,18),680) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 24 9 19
private theorem check10_6 : sample.check ((9,19),704) entries=true := by
  apply check_from_cache sample ((9,19),704) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 24 9 20
private theorem check10_7 : sample.check ((9,20),700) entries=true := by
  apply check_from_cache sample ((9,20),700) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 24 9 21
private theorem check10_8 : sample.check ((9,21),685) entries=true := by
  apply check_from_cache sample ((9,21),685) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 24 9 22
private theorem check10_9 : sample.check ((9,22),640) entries=true := by
  apply check_from_cache sample ((9,22),640) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 24 9 23
private theorem check10_10 : sample.check ((9,23),581) entries=true := by
  apply check_from_cache sample ((9,23),581) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_11 : sample.check ((10,15),436) entries=true := by decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,23),616) entries && (sample.check ((9,14),440) entries && (sample.check ((9,15),527) entries && (sample.check ((9,16),590) entries && (sample.check ((9,17),648) entries && (sample.check ((9,18),680) entries && (sample.check ((9,19),704) entries && (sample.check ((9,20),700) entries && (sample.check ((9,21),685) entries && (sample.check ((9,22),640) entries && (sample.check ((9,23),581) entries && (sample.check ((10,15),436) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N24
