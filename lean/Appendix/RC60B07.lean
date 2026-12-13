import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols7_0 : List Nat := columnHints% 60 8 49
private theorem check7_0 : sample.check ((8,49),13840) entries=true := by
  apply check_from_cache sample ((8,49),13840) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 60 8 50
private theorem check7_1 : sample.check ((8,50),13760) entries=true := by
  apply check_from_cache sample ((8,50),13760) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 60 8 51
private theorem check7_2 : sample.check ((8,51),13622) entries=true := by
  apply check_from_cache sample ((8,51),13622) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 60 8 52
private theorem check7_3 : sample.check ((8,52),13463) entries=true := by
  apply check_from_cache sample ((8,52),13463) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 60 8 53
private theorem check7_4 : sample.check ((8,53),13244) entries=true := by
  apply check_from_cache sample ((8,53),13244) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 60 8 54
private theorem check7_5 : sample.check ((8,54),13001) entries=true := by
  apply check_from_cache sample ((8,54),13001) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 60 8 55
private theorem check7_6 : sample.check ((8,55),12696) entries=true := by
  apply check_from_cache sample ((8,55),12696) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 60 8 56
private theorem check7_7 : sample.check ((8,56),12364) entries=true := by
  apply check_from_cache sample ((8,56),12364) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 60 9 37
private theorem check7_8 : sample.check ((9,37),12437) entries=true := by
  apply check_from_cache sample ((9,37),12437) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 60 9 38
private theorem check7_9 : sample.check ((9,38),12712) entries=true := by
  apply check_from_cache sample ((9,38),12712) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 60 9 39
private theorem check7_10 : sample.check ((9,39),12985) entries=true := by
  apply check_from_cache sample ((9,39),12985) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 60 9 40
private theorem check7_11 : sample.check ((9,40),13210) entries=true := by
  apply check_from_cache sample ((9,40),13210) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,49),13840) entries && (sample.check ((8,50),13760) entries && (sample.check ((8,51),13622) entries && (sample.check ((8,52),13463) entries && (sample.check ((8,53),13244) entries && (sample.check ((8,54),13001) entries && (sample.check ((8,55),12696) entries && (sample.check ((8,56),12364) entries && (sample.check ((9,37),12437) entries && (sample.check ((9,38),12712) entries && (sample.check ((9,39),12985) entries && (sample.check ((9,40),13210) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N60
