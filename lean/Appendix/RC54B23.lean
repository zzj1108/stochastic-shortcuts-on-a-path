import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols23_0 : List Nat := columnHints% 54 15 34
private theorem check23_0 : sample.check ((15,34),8520) entries=true := by
  apply check_from_cache sample ((15,34),8520) cols23_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_1 : List Nat := columnHints% 54 15 35
private theorem check23_1 : sample.check ((15,35),8815) entries=true := by
  apply check_from_cache sample ((15,35),8815) cols23_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_2 : List Nat := columnHints% 54 15 36
private theorem check23_2 : sample.check ((15,36),9060) entries=true := by
  apply check_from_cache sample ((15,36),9060) cols23_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_3 : List Nat := columnHints% 54 15 37
private theorem check23_3 : sample.check ((15,37),9297) entries=true := by
  apply check_from_cache sample ((15,37),9297) cols23_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_4 : List Nat := columnHints% 54 15 38
private theorem check23_4 : sample.check ((15,38),9482) entries=true := by
  apply check_from_cache sample ((15,38),9482) cols23_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_5 : List Nat := columnHints% 54 15 39
private theorem check23_5 : sample.check ((15,39),9656) entries=true := by
  apply check_from_cache sample ((15,39),9656) cols23_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_6 : List Nat := columnHints% 54 15 40
private theorem check23_6 : sample.check ((15,40),9776) entries=true := by
  apply check_from_cache sample ((15,40),9776) cols23_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_7 : List Nat := columnHints% 54 15 41
private theorem check23_7 : sample.check ((15,41),9882) entries=true := by
  apply check_from_cache sample ((15,41),9882) cols23_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_8 : List Nat := columnHints% 54 15 42
private theorem check23_8 : sample.check ((15,42),9932) entries=true := by
  apply check_from_cache sample ((15,42),9932) cols23_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_9 : List Nat := columnHints% 54 15 43
private theorem check23_9 : sample.check ((15,43),9965) entries=true := by
  apply check_from_cache sample ((15,43),9965) cols23_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_10 : List Nat := columnHints% 54 15 44
private theorem check23_10 : sample.check ((15,44),9940) entries=true := by
  apply check_from_cache sample ((15,44),9940) cols23_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_11 : List Nat := columnHints% 54 15 45
private theorem check23_11 : sample.check ((15,45),9895) entries=true := by
  apply check_from_cache sample ((15,45),9895) cols23_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,34),8520) entries && (sample.check ((15,35),8815) entries && (sample.check ((15,36),9060) entries && (sample.check ((15,37),9297) entries && (sample.check ((15,38),9482) entries && (sample.check ((15,39),9656) entries && (sample.check ((15,40),9776) entries && (sample.check ((15,41),9882) entries && (sample.check ((15,42),9932) entries && (sample.check ((15,43),9965) entries && (sample.check ((15,44),9940) entries && (sample.check ((15,45),9895) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N54
