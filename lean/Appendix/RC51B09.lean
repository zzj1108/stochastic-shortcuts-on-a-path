import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols9_0 : List Nat := columnHints% 51 8 47
private theorem check9_0 : sample.check ((8,47),7752) entries=true := by
  apply check_from_cache sample ((8,47),7752) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 51 8 48
private theorem check9_1 : sample.check ((8,48),7494) entries=true := by
  apply check_from_cache sample ((8,48),7494) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 51 9 30
private theorem check9_2 : sample.check ((9,30),7230) entries=true := by
  apply check_from_cache sample ((9,30),7230) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 51 9 31
private theorem check9_3 : sample.check ((9,31),7485) entries=true := by
  apply check_from_cache sample ((9,31),7485) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 51 9 32
private theorem check9_4 : sample.check ((9,32),7700) entries=true := by
  apply check_from_cache sample ((9,32),7700) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 51 9 33
private theorem check9_5 : sample.check ((9,33),7913) entries=true := by
  apply check_from_cache sample ((9,33),7913) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 51 9 34
private theorem check9_6 : sample.check ((9,34),8084) entries=true := by
  apply check_from_cache sample ((9,34),8084) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 51 9 35
private theorem check9_7 : sample.check ((9,35),8250) entries=true := by
  apply check_from_cache sample ((9,35),8250) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 51 9 36
private theorem check9_8 : sample.check ((9,36),8372) entries=true := by
  apply check_from_cache sample ((9,36),8372) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 51 9 37
private theorem check9_9 : sample.check ((9,37),8486) entries=true := by
  apply check_from_cache sample ((9,37),8486) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 51 9 38
private theorem check9_10 : sample.check ((9,38),8554) entries=true := by
  apply check_from_cache sample ((9,38),8554) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 51 9 39
private theorem check9_11 : sample.check ((9,39),8611) entries=true := by
  apply check_from_cache sample ((9,39),8611) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,47),7752) entries && (sample.check ((8,48),7494) entries && (sample.check ((9,30),7230) entries && (sample.check ((9,31),7485) entries && (sample.check ((9,32),7700) entries && (sample.check ((9,33),7913) entries && (sample.check ((9,34),8084) entries && (sample.check ((9,35),8250) entries && (sample.check ((9,36),8372) entries && (sample.check ((9,37),8486) entries && (sample.check ((9,38),8554) entries && (sample.check ((9,39),8611) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N51
