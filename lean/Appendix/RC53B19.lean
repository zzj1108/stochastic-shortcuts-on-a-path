import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols19_0 : List Nat := columnHints% 53 15 42
private theorem check19_0 : sample.check ((15,42),9360) entries=true := by
  apply check_from_cache sample ((15,42),9360) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 53 15 43
private theorem check19_1 : sample.check ((15,43),9364) entries=true := by
  apply check_from_cache sample ((15,43),9364) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 53 15 44
private theorem check19_2 : sample.check ((15,44),9310) entries=true := by
  apply check_from_cache sample ((15,44),9310) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 53 15 45
private theorem check19_3 : sample.check ((15,45),9235) entries=true := by
  apply check_from_cache sample ((15,45),9235) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 53 15 46
private theorem check19_4 : sample.check ((15,46),9100) entries=true := by
  apply check_from_cache sample ((15,46),9100) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 53 15 47
private theorem check19_5 : sample.check ((15,47),8941) entries=true := by
  apply check_from_cache sample ((15,47),8941) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 53 15 48
private theorem check19_6 : sample.check ((15,48),8720) entries=true := by
  apply check_from_cache sample ((15,48),8720) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_7 : sample.check ((15,49),8472) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((16,35),8196) entries=true := by decide +kernel
private theorem check19_9 : sample.check ((16,36),8449) entries=true := by decide +kernel
private theorem check19_10 : sample.check ((16,37),8650) entries=true := by decide +kernel
private def cols19_11 : List Nat := columnHints% 53 16 38
private theorem check19_11 : sample.check ((16,38),8840) entries=true := by
  apply check_from_cache sample ((16,38),8840) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,42),9360) entries && (sample.check ((15,43),9364) entries && (sample.check ((15,44),9310) entries && (sample.check ((15,45),9235) entries && (sample.check ((15,46),9100) entries && (sample.check ((15,47),8941) entries && (sample.check ((15,48),8720) entries && (sample.check ((15,49),8472) entries && (sample.check ((16,35),8196) entries && (sample.check ((16,36),8449) entries && (sample.check ((16,37),8650) entries && (sample.check ((16,38),8840) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N53
