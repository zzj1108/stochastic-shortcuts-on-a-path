import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols5_0 : List Nat := columnHints% 60 7 44
private theorem check5_0 : sample.check ((7,44),13584) entries=true := by
  apply check_from_cache sample ((7,44),13584) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 60 7 45
private theorem check5_1 : sample.check ((7,45),13677) entries=true := by
  apply check_from_cache sample ((7,45),13677) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 60 7 46
private theorem check5_2 : sample.check ((7,46),13718) entries=true := by
  apply check_from_cache sample ((7,46),13718) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 60 7 47
private theorem check5_3 : sample.check ((7,47),13746) entries=true := by
  apply check_from_cache sample ((7,47),13746) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 60 7 48
private theorem check5_4 : sample.check ((7,48),13720) entries=true := by
  apply check_from_cache sample ((7,48),13720) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 60 7 49
private theorem check5_5 : sample.check ((7,49),13678) entries=true := by
  apply check_from_cache sample ((7,49),13678) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 60 7 50
private theorem check5_6 : sample.check ((7,50),13580) entries=true := by
  apply check_from_cache sample ((7,50),13580) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 60 7 51
private theorem check5_7 : sample.check ((7,51),13463) entries=true := by
  apply check_from_cache sample ((7,51),13463) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 60 7 52
private theorem check5_8 : sample.check ((7,52),13288) entries=true := by
  apply check_from_cache sample ((7,52),13288) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 60 7 53
private theorem check5_9 : sample.check ((7,53),13091) entries=true := by
  apply check_from_cache sample ((7,53),13091) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 60 7 54
private theorem check5_10 : sample.check ((7,54),12834) entries=true := by
  apply check_from_cache sample ((7,54),12834) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 60 7 55
private theorem check5_11 : sample.check ((7,55),12552) entries=true := by
  apply check_from_cache sample ((7,55),12552) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,44),13584) entries && (sample.check ((7,45),13677) entries && (sample.check ((7,46),13718) entries && (sample.check ((7,47),13746) entries && (sample.check ((7,48),13720) entries && (sample.check ((7,49),13678) entries && (sample.check ((7,50),13580) entries && (sample.check ((7,51),13463) entries && (sample.check ((7,52),13288) entries && (sample.check ((7,53),13091) entries && (sample.check ((7,54),12834) entries && (sample.check ((7,55),12552) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N60
