import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols8_0 : List Nat := columnHints% 58 7 52
private theorem check8_0 : sample.check ((7,52),11660) entries=true := by
  apply check_from_cache sample ((7,52),11660) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 58 7 53
private theorem check8_1 : sample.check ((7,53),11403) entries=true := by
  apply check_from_cache sample ((7,53),11403) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 58 7 54
private theorem check8_2 : sample.check ((7,54),11086) entries=true := by
  apply check_from_cache sample ((7,54),11086) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 58 7 55
private theorem check8_3 : sample.check ((7,55),10742) entries=true := by
  apply check_from_cache sample ((7,55),10742) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 58 8 35
private theorem check8_4 : sample.check ((8,35),10946) entries=true := by
  apply check_from_cache sample ((8,35),10946) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 58 8 36
private theorem check8_5 : sample.check ((8,36),11235) entries=true := by
  apply check_from_cache sample ((8,36),11235) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 58 8 37
private theorem check8_6 : sample.check ((8,37),11480) entries=true := by
  apply check_from_cache sample ((8,37),11480) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 58 8 38
private theorem check8_7 : sample.check ((8,38),11723) entries=true := by
  apply check_from_cache sample ((8,38),11723) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 58 8 39
private theorem check8_8 : sample.check ((8,39),11920) entries=true := by
  apply check_from_cache sample ((8,39),11920) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 58 8 40
private theorem check8_9 : sample.check ((8,40),12112) entries=true := by
  apply check_from_cache sample ((8,40),12112) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 58 8 41
private theorem check8_10 : sample.check ((8,41),12256) entries=true := by
  apply check_from_cache sample ((8,41),12256) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 58 8 42
private theorem check8_11 : sample.check ((8,42),12392) entries=true := by
  apply check_from_cache sample ((8,42),12392) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,52),11660) entries && (sample.check ((7,53),11403) entries && (sample.check ((7,54),11086) entries && (sample.check ((7,55),10742) entries && (sample.check ((8,35),10946) entries && (sample.check ((8,36),11235) entries && (sample.check ((8,37),11480) entries && (sample.check ((8,38),11723) entries && (sample.check ((8,39),11920) entries && (sample.check ((8,40),12112) entries && (sample.check ((8,41),12256) entries && (sample.check ((8,42),12392) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N58
