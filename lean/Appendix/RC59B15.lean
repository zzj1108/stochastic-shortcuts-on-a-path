import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols15_0 : List Nat := columnHints% 59 13 41
private theorem check15_0 : sample.check ((13,41),12862) entries=true := by
  apply check_from_cache sample ((13,41),12862) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 59 13 42
private theorem check15_1 : sample.check ((13,42),13034) entries=true := by
  apply check_from_cache sample ((13,42),13034) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 59 13 43
private theorem check15_2 : sample.check ((13,43),13195) entries=true := by
  apply check_from_cache sample ((13,43),13195) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 59 13 44
private theorem check15_3 : sample.check ((13,44),13300) entries=true := by
  apply check_from_cache sample ((13,44),13300) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 59 13 45
private theorem check15_4 : sample.check ((13,45),13391) entries=true := by
  apply check_from_cache sample ((13,45),13391) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 59 13 46
private theorem check15_5 : sample.check ((13,46),13424) entries=true := by
  apply check_from_cache sample ((13,46),13424) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 59 13 47
private theorem check15_6 : sample.check ((13,47),13440) entries=true := by
  apply check_from_cache sample ((13,47),13440) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 59 13 48
private theorem check15_7 : sample.check ((13,48),13396) entries=true := by
  apply check_from_cache sample ((13,48),13396) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 59 13 49
private theorem check15_8 : sample.check ((13,49),13332) entries=true := by
  apply check_from_cache sample ((13,49),13332) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 59 13 50
private theorem check15_9 : sample.check ((13,50),13206) entries=true := by
  apply check_from_cache sample ((13,50),13206) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 59 13 51
private theorem check15_10 : sample.check ((13,51),13057) entries=true := by
  apply check_from_cache sample ((13,51),13057) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 59 13 52
private theorem check15_11 : sample.check ((13,52),12844) entries=true := by
  apply check_from_cache sample ((13,52),12844) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,41),12862) entries && (sample.check ((13,42),13034) entries && (sample.check ((13,43),13195) entries && (sample.check ((13,44),13300) entries && (sample.check ((13,45),13391) entries && (sample.check ((13,46),13424) entries && (sample.check ((13,47),13440) entries && (sample.check ((13,48),13396) entries && (sample.check ((13,49),13332) entries && (sample.check ((13,50),13206) entries && (sample.check ((13,51),13057) entries && (sample.check ((13,52),12844) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N59
