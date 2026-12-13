import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols0_0 : List Nat := columnHints% 30 0 15
private theorem check0_0 : sample.check ((0,15),952) entries=true := by
  apply check_from_cache sample ((0,15),952) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 30 0 16
private theorem check0_1 : sample.check ((0,16),1036) entries=true := by
  apply check_from_cache sample ((0,16),1036) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 30 0 17
private theorem check0_2 : sample.check ((0,17),1104) entries=true := by
  apply check_from_cache sample ((0,17),1104) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 30 0 18
private theorem check0_3 : sample.check ((0,18),1176) entries=true := by
  apply check_from_cache sample ((0,18),1176) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 30 0 19
private theorem check0_4 : sample.check ((0,19),1230) entries=true := by
  apply check_from_cache sample ((0,19),1230) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 30 0 20
private theorem check0_5 : sample.check ((0,20),1285) entries=true := by
  apply check_from_cache sample ((0,20),1285) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 30 0 21
private theorem check0_6 : sample.check ((0,21),1320) entries=true := by
  apply check_from_cache sample ((0,21),1320) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 30 0 22
private theorem check0_7 : sample.check ((0,22),1353) entries=true := by
  apply check_from_cache sample ((0,22),1353) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 30 0 23
private theorem check0_8 : sample.check ((0,23),1364) entries=true := by
  apply check_from_cache sample ((0,23),1364) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 30 0 24
private theorem check0_9 : sample.check ((0,24),1370) entries=true := by
  apply check_from_cache sample ((0,24),1370) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 30 0 25
private theorem check0_10 : sample.check ((0,25),1352) entries=true := by
  apply check_from_cache sample ((0,25),1352) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 30 0 26
private theorem check0_11 : sample.check ((0,26),1326) entries=true := by
  apply check_from_cache sample ((0,26),1326) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,15),952) entries && (sample.check ((0,16),1036) entries && (sample.check ((0,17),1104) entries && (sample.check ((0,18),1176) entries && (sample.check ((0,19),1230) entries && (sample.check ((0,20),1285) entries && (sample.check ((0,21),1320) entries && (sample.check ((0,22),1353) entries && (sample.check ((0,23),1364) entries && (sample.check ((0,24),1370) entries && (sample.check ((0,25),1352) entries && (sample.check ((0,26),1326) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N30
