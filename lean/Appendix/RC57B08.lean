import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols8_0 : List Nat := columnHints% 57 8 48
private theorem check8_0 : sample.check ((8,48),11766) entries=true := by
  apply check_from_cache sample ((8,48),11766) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 57 8 49
private theorem check8_1 : sample.check ((8,49),11620) entries=true := by
  apply check_from_cache sample ((8,49),11620) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 57 8 50
private theorem check8_2 : sample.check ((8,50),11453) entries=true := by
  apply check_from_cache sample ((8,50),11453) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 57 8 51
private theorem check8_3 : sample.check ((8,51),11228) entries=true := by
  apply check_from_cache sample ((8,51),11228) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 57 8 52
private theorem check8_4 : sample.check ((8,52),10979) entries=true := by
  apply check_from_cache sample ((8,52),10979) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 57 8 53
private theorem check8_5 : sample.check ((8,53),10670) entries=true := by
  apply check_from_cache sample ((8,53),10670) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 57 9 35
private theorem check8_6 : sample.check ((9,35),10614) entries=true := by
  apply check_from_cache sample ((9,35),10614) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 57 9 36
private theorem check8_7 : sample.check ((9,36),10868) entries=true := by
  apply check_from_cache sample ((9,36),10868) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 57 9 37
private theorem check8_8 : sample.check ((9,37),11120) entries=true := by
  apply check_from_cache sample ((9,37),11120) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 57 9 38
private theorem check8_9 : sample.check ((9,38),11326) entries=true := by
  apply check_from_cache sample ((9,38),11326) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 57 9 39
private theorem check8_10 : sample.check ((9,39),11527) entries=true := by
  apply check_from_cache sample ((9,39),11527) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 57 9 40
private theorem check8_11 : sample.check ((9,40),11680) entries=true := by
  apply check_from_cache sample ((9,40),11680) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,48),11766) entries && (sample.check ((8,49),11620) entries && (sample.check ((8,50),11453) entries && (sample.check ((8,51),11228) entries && (sample.check ((8,52),10979) entries && (sample.check ((8,53),10670) entries && (sample.check ((9,35),10614) entries && (sample.check ((9,36),10868) entries && (sample.check ((9,37),11120) entries && (sample.check ((9,38),11326) entries && (sample.check ((9,39),11527) entries && (sample.check ((9,40),11680) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N57
