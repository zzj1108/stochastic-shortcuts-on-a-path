import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols10_0 : List Nat := columnHints% 43 8 35
private theorem check10_0 : sample.check ((8,35),5096) entries=true := by
  apply check_from_cache sample ((8,35),5096) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 43 8 36
private theorem check10_1 : sample.check ((8,36),5055) entries=true := by
  apply check_from_cache sample ((8,36),5055) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 43 8 37
private theorem check10_2 : sample.check ((8,37),4970) entries=true := by
  apply check_from_cache sample ((8,37),4970) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 43 8 38
private theorem check10_3 : sample.check ((8,38),4868) entries=true := by
  apply check_from_cache sample ((8,38),4868) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 43 8 39
private theorem check10_4 : sample.check ((8,39),4720) entries=true := by
  apply check_from_cache sample ((8,39),4720) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 43 8 40
private theorem check10_5 : sample.check ((8,40),4552) entries=true := by
  apply check_from_cache sample ((8,40),4552) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 43 8 41
private theorem check10_6 : sample.check ((8,41),4336) entries=true := by
  apply check_from_cache sample ((8,41),4336) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 43 8 42
private theorem check10_7 : sample.check ((8,42),4097) entries=true := by
  apply check_from_cache sample ((8,42),4097) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 43 9 25
private theorem check10_8 : sample.check ((9,25),4163) entries=true := by
  apply check_from_cache sample ((9,25),4163) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 43 9 26
private theorem check10_9 : sample.check ((9,26),4344) entries=true := by
  apply check_from_cache sample ((9,26),4344) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 43 9 27
private theorem check10_10 : sample.check ((9,27),4524) entries=true := by
  apply check_from_cache sample ((9,27),4524) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 43 9 28
private theorem check10_11 : sample.check ((9,28),4668) entries=true := by
  apply check_from_cache sample ((9,28),4668) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,35),5096) entries && (sample.check ((8,36),5055) entries && (sample.check ((8,37),4970) entries && (sample.check ((8,38),4868) entries && (sample.check ((8,39),4720) entries && (sample.check ((8,40),4552) entries && (sample.check ((8,41),4336) entries && (sample.check ((8,42),4097) entries && (sample.check ((9,25),4163) entries && (sample.check ((9,26),4344) entries && (sample.check ((9,27),4524) entries && (sample.check ((9,28),4668) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N43
