import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols11_0 : List Nat := columnHints% 26 9 24
private theorem check11_0 : sample.check ((9,24),854) entries=true := by
  apply check_from_cache sample ((9,24),854) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 26 9 25
private theorem check11_1 : sample.check ((9,25),780) entries=true := by
  apply check_from_cache sample ((9,25),780) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_2 : sample.check ((10,16),635) entries=true := by decide +kernel
private theorem check11_3 : sample.check ((10,17),716) entries=true := by decide +kernel
private def cols11_4 : List Nat := columnHints% 26 10 18
private theorem check11_4 : sample.check ((10,18),792) entries=true := by
  apply check_from_cache sample ((10,18),792) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 26 10 19
private theorem check11_5 : sample.check ((10,19),840) entries=true := by
  apply check_from_cache sample ((10,19),840) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 26 10 20
private theorem check11_6 : sample.check ((10,20),880) entries=true := by
  apply check_from_cache sample ((10,20),880) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 26 10 21
private theorem check11_7 : sample.check ((10,21),890) entries=true := by
  apply check_from_cache sample ((10,21),890) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 26 10 22
private theorem check11_8 : sample.check ((10,22),889) entries=true := by
  apply check_from_cache sample ((10,22),889) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 26 10 23
private theorem check11_9 : sample.check ((10,23),856) entries=true := by
  apply check_from_cache sample ((10,23),856) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_10 : sample.check ((10,24),809) entries=true := by decide +kernel
private theorem check11_11 : sample.check ((10,25),728) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,24),854) entries && (sample.check ((9,25),780) entries && (sample.check ((10,16),635) entries && (sample.check ((10,17),716) entries && (sample.check ((10,18),792) entries && (sample.check ((10,19),840) entries && (sample.check ((10,20),880) entries && (sample.check ((10,21),890) entries && (sample.check ((10,22),889) entries && (sample.check ((10,23),856) entries && (sample.check ((10,24),809) entries && (sample.check ((10,25),728) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N26
