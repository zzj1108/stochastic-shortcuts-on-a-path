import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols11_0 : List Nat := columnHints% 57 10 45
private theorem check11_0 : sample.check ((10,45),12104) entries=true := by
  apply check_from_cache sample ((10,45),12104) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 57 10 46
private theorem check11_1 : sample.check ((10,46),12089) entries=true := by
  apply check_from_cache sample ((10,46),12089) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 57 10 47
private theorem check11_2 : sample.check ((10,47),12018) entries=true := by
  apply check_from_cache sample ((10,47),12018) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 57 10 48
private theorem check11_3 : sample.check ((10,48),11928) entries=true := by
  apply check_from_cache sample ((10,48),11928) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 57 10 49
private theorem check11_4 : sample.check ((10,49),11780) entries=true := by
  apply check_from_cache sample ((10,49),11780) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 57 10 50
private theorem check11_5 : sample.check ((10,50),11610) entries=true := by
  apply check_from_cache sample ((10,50),11610) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 57 10 51
private theorem check11_6 : sample.check ((10,51),11380) entries=true := by
  apply check_from_cache sample ((10,51),11380) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 57 10 52
private theorem check11_7 : sample.check ((10,52),11125) entries=true := by
  apply check_from_cache sample ((10,52),11125) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 57 10 53
private theorem check11_8 : sample.check ((10,53),10808) entries=true := by
  apply check_from_cache sample ((10,53),10808) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 57 10 54
private theorem check11_9 : sample.check ((10,54),10463) entries=true := by
  apply check_from_cache sample ((10,54),10463) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 57 11 35
private theorem check11_10 : sample.check ((11,35),10571) entries=true := by
  apply check_from_cache sample ((11,35),10571) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 57 11 36
private theorem check11_11 : sample.check ((11,36),10844) entries=true := by
  apply check_from_cache sample ((11,36),10844) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,45),12104) entries && (sample.check ((10,46),12089) entries && (sample.check ((10,47),12018) entries && (sample.check ((10,48),11928) entries && (sample.check ((10,49),11780) entries && (sample.check ((10,50),11610) entries && (sample.check ((10,51),11380) entries && (sample.check ((10,52),11125) entries && (sample.check ((10,53),10808) entries && (sample.check ((10,54),10463) entries && (sample.check ((11,35),10571) entries && (sample.check ((11,36),10844) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N57
