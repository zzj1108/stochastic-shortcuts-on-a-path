import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols9_0 : List Nat := columnHints% 47 8 33
private theorem check9_0 : sample.check ((8,33),6500) entries=true := by
  apply check_from_cache sample ((8,33),6500) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 47 8 34
private theorem check9_1 : sample.check ((8,34),6599) entries=true := by
  apply check_from_cache sample ((8,34),6599) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 47 8 35
private theorem check9_2 : sample.check ((8,35),6656) entries=true := by
  apply check_from_cache sample ((8,35),6656) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 47 8 36
private theorem check9_3 : sample.check ((8,36),6703) entries=true := by
  apply check_from_cache sample ((8,36),6703) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 47 8 37
private theorem check9_4 : sample.check ((8,37),6706) entries=true := by
  apply check_from_cache sample ((8,37),6706) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 47 8 38
private theorem check9_5 : sample.check ((8,38),6696) entries=true := by
  apply check_from_cache sample ((8,38),6696) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 47 8 39
private theorem check9_6 : sample.check ((8,39),6640) entries=true := by
  apply check_from_cache sample ((8,39),6640) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 47 8 40
private theorem check9_7 : sample.check ((8,40),6568) entries=true := by
  apply check_from_cache sample ((8,40),6568) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 47 8 41
private theorem check9_8 : sample.check ((8,41),6448) entries=true := by
  apply check_from_cache sample ((8,41),6448) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 47 8 42
private theorem check9_9 : sample.check ((8,42),6309) entries=true := by
  apply check_from_cache sample ((8,42),6309) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 47 8 43
private theorem check9_10 : sample.check ((8,43),6120) entries=true := by
  apply check_from_cache sample ((8,43),6120) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 47 8 44
private theorem check9_11 : sample.check ((8,44),5909) entries=true := by
  apply check_from_cache sample ((8,44),5909) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,33),6500) entries && (sample.check ((8,34),6599) entries && (sample.check ((8,35),6656) entries && (sample.check ((8,36),6703) entries && (sample.check ((8,37),6706) entries && (sample.check ((8,38),6696) entries && (sample.check ((8,39),6640) entries && (sample.check ((8,40),6568) entries && (sample.check ((8,41),6448) entries && (sample.check ((8,42),6309) entries && (sample.check ((8,43),6120) entries && (sample.check ((8,44),5909) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N47
