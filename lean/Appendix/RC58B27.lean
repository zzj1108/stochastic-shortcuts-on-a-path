import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols27_0 : List Nat := columnHints% 58 19 46
private theorem check27_0 : sample.check ((19,46),11804) entries=true := by
  apply check_from_cache sample ((19,46),11804) cols27_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols27_1 : List Nat := columnHints% 58 19 47
private theorem check27_1 : sample.check ((19,47),11829) entries=true := by
  apply check_from_cache sample ((19,47),11829) cols27_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols27_2 : List Nat := columnHints% 58 19 48
private theorem check27_2 : sample.check ((19,48),11788) entries=true := by
  apply check_from_cache sample ((19,48),11788) cols27_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check27_3 : sample.check ((19,49),11723) entries=true := by decide +kernel
private theorem check27_4 : sample.check ((19,50),11590) entries=true := by decide +kernel
private theorem check27_5 : sample.check ((19,51),11430) entries=true := by decide +kernel
private theorem check27_6 : sample.check ((19,52),11200) entries=true := by decide +kernel
private theorem check27_7 : sample.check ((19,53),10940) entries=true := by decide +kernel
private theorem check27_8 : sample.check ((20,41),10800) entries=true := by decide +kernel
private theorem check27_9 : sample.check ((20,42),11041) entries=true := by decide +kernel
private theorem check27_10 : sample.check ((20,43),11220) entries=true := by decide +kernel
private theorem check27_11 : sample.check ((20,44),11382) entries=true := by decide +kernel
theorem block27 : group27.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,46),11804) entries && (sample.check ((19,47),11829) entries && (sample.check ((19,48),11788) entries && (sample.check ((19,49),11723) entries && (sample.check ((19,50),11590) entries && (sample.check ((19,51),11430) entries && (sample.check ((19,52),11200) entries && (sample.check ((19,53),10940) entries && (sample.check ((20,41),10800) entries && (sample.check ((20,42),11041) entries && (sample.check ((20,43),11220) entries && (sample.check ((20,44),11382) entries && (true)))))))))))))=true
  simp only [check27_0,check27_1,check27_2,check27_3,check27_4,check27_5,check27_6,check27_7,check27_8,check27_9,check27_10,check27_11,Bool.true_and]
end Shortcuts.Appendix.N58
