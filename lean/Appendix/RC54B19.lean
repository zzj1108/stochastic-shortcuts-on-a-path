import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols19_0 : List Nat := columnHints% 54 12 47
private theorem check19_0 : sample.check ((12,47),9894) entries=true := by
  apply check_from_cache sample ((12,47),9894) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 54 12 48
private theorem check19_1 : sample.check ((12,48),9717) entries=true := by
  apply check_from_cache sample ((12,48),9717) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 54 12 49
private theorem check19_2 : sample.check ((12,49),9480) entries=true := by
  apply check_from_cache sample ((12,49),9480) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 54 12 50
private theorem check19_3 : sample.check ((12,50),9217) entries=true := by
  apply check_from_cache sample ((12,50),9217) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 54 12 51
private theorem check19_4 : sample.check ((12,51),8892) entries=true := by
  apply check_from_cache sample ((12,51),8892) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 54 12 52
private theorem check19_5 : sample.check ((12,52),8538) entries=true := by
  apply check_from_cache sample ((12,52),8538) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 54 13 32
private theorem check19_6 : sample.check ((13,32),8304) entries=true := by
  apply check_from_cache sample ((13,32),8304) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 54 13 33
private theorem check19_7 : sample.check ((13,33),8625) entries=true := by
  apply check_from_cache sample ((13,33),8625) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 54 13 34
private theorem check19_8 : sample.check ((13,34),8900) entries=true := by
  apply check_from_cache sample ((13,34),8900) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 54 13 35
private theorem check19_9 : sample.check ((13,35),9171) entries=true := by
  apply check_from_cache sample ((13,35),9171) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 54 13 36
private theorem check19_10 : sample.check ((13,36),9394) entries=true := by
  apply check_from_cache sample ((13,36),9394) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 54 13 37
private theorem check19_11 : sample.check ((13,37),9610) entries=true := by
  apply check_from_cache sample ((13,37),9610) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,47),9894) entries && (sample.check ((12,48),9717) entries && (sample.check ((12,49),9480) entries && (sample.check ((12,50),9217) entries && (sample.check ((12,51),8892) entries && (sample.check ((12,52),8538) entries && (sample.check ((13,32),8304) entries && (sample.check ((13,33),8625) entries && (sample.check ((13,34),8900) entries && (sample.check ((13,35),9171) entries && (sample.check ((13,36),9394) entries && (sample.check ((13,37),9610) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N54
