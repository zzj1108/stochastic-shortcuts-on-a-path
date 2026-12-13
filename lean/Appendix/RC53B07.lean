import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols7_0 : List Nat := columnHints% 53 7 43
private theorem check7_0 : sample.check ((7,43),9498) entries=true := by
  apply check_from_cache sample ((7,43),9498) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 53 7 44
private theorem check7_1 : sample.check ((7,44),9426) entries=true := by
  apply check_from_cache sample ((7,44),9426) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 53 7 45
private theorem check7_2 : sample.check ((7,45),9337) entries=true := by
  apply check_from_cache sample ((7,45),9337) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 53 7 46
private theorem check7_3 : sample.check ((7,46),9196) entries=true := by
  apply check_from_cache sample ((7,46),9196) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 53 7 47
private theorem check7_4 : sample.check ((7,47),9035) entries=true := by
  apply check_from_cache sample ((7,47),9035) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 53 7 48
private theorem check7_5 : sample.check ((7,48),8820) entries=true := by
  apply check_from_cache sample ((7,48),8820) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 53 7 49
private theorem check7_6 : sample.check ((7,49),8582) entries=true := by
  apply check_from_cache sample ((7,49),8582) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 53 7 50
private theorem check7_7 : sample.check ((7,50),8288) entries=true := by
  apply check_from_cache sample ((7,50),8288) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 53 8 32
private theorem check7_8 : sample.check ((8,32),8362) entries=true := by
  apply check_from_cache sample ((8,32),8362) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 53 8 33
private theorem check7_9 : sample.check ((8,33),8588) entries=true := by
  apply check_from_cache sample ((8,33),8588) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 53 8 34
private theorem check7_10 : sample.check ((8,34),8813) entries=true := by
  apply check_from_cache sample ((8,34),8813) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 53 8 35
private theorem check7_11 : sample.check ((8,35),8996) entries=true := by
  apply check_from_cache sample ((8,35),8996) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,43),9498) entries && (sample.check ((7,44),9426) entries && (sample.check ((7,45),9337) entries && (sample.check ((7,46),9196) entries && (sample.check ((7,47),9035) entries && (sample.check ((7,48),8820) entries && (sample.check ((7,49),8582) entries && (sample.check ((7,50),8288) entries && (sample.check ((8,32),8362) entries && (sample.check ((8,33),8588) entries && (sample.check ((8,34),8813) entries && (sample.check ((8,35),8996) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N53
