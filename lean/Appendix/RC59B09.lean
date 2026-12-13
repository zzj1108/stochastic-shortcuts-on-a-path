import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols9_0 : List Nat := columnHints% 59 9 48
private theorem check9_0 : sample.check ((9,48),13300) entries=true := by
  apply check_from_cache sample ((9,48),13300) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 59 9 49
private theorem check9_1 : sample.check ((9,49),13229) entries=true := by
  apply check_from_cache sample ((9,49),13229) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 59 9 50
private theorem check9_2 : sample.check ((9,50),13100) entries=true := by
  apply check_from_cache sample ((9,50),13100) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 59 9 51
private theorem check9_3 : sample.check ((9,51),12950) entries=true := by
  apply check_from_cache sample ((9,51),12950) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 59 9 52
private theorem check9_4 : sample.check ((9,52),12740) entries=true := by
  apply check_from_cache sample ((9,52),12740) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 59 9 53
private theorem check9_5 : sample.check ((9,53),12506) entries=true := by
  apply check_from_cache sample ((9,53),12506) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 59 9 54
private theorem check9_6 : sample.check ((9,54),12210) entries=true := by
  apply check_from_cache sample ((9,54),12210) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 59 9 55
private theorem check9_7 : sample.check ((9,55),11887) entries=true := by
  apply check_from_cache sample ((9,55),11887) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 59 10 36
private theorem check9_8 : sample.check ((10,36),11727) entries=true := by
  apply check_from_cache sample ((10,36),11727) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 59 10 37
private theorem check9_9 : sample.check ((10,37),12012) entries=true := by
  apply check_from_cache sample ((10,37),12012) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 59 10 38
private theorem check9_10 : sample.check ((10,38),12295) entries=true := by
  apply check_from_cache sample ((10,38),12295) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 59 10 39
private theorem check9_11 : sample.check ((10,39),12530) entries=true := by
  apply check_from_cache sample ((10,39),12530) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,48),13300) entries && (sample.check ((9,49),13229) entries && (sample.check ((9,50),13100) entries && (sample.check ((9,51),12950) entries && (sample.check ((9,52),12740) entries && (sample.check ((9,53),12506) entries && (sample.check ((9,54),12210) entries && (sample.check ((9,55),11887) entries && (sample.check ((10,36),11727) entries && (sample.check ((10,37),12012) entries && (sample.check ((10,38),12295) entries && (sample.check ((10,39),12530) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N59
