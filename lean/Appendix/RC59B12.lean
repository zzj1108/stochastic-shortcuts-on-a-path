import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols12_0 : List Nat := columnHints% 59 11 44
private theorem check12_0 : sample.check ((11,44),13360) entries=true := by
  apply check_from_cache sample ((11,44),13360) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 59 11 45
private theorem check12_1 : sample.check ((11,45),13440) entries=true := by
  apply check_from_cache sample ((11,45),13440) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 59 11 46
private theorem check12_2 : sample.check ((11,46),13464) entries=true := by
  apply check_from_cache sample ((11,46),13464) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 59 11 47
private theorem check12_3 : sample.check ((11,47),13472) entries=true := by
  apply check_from_cache sample ((11,47),13472) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 59 11 48
private theorem check12_4 : sample.check ((11,48),13422) entries=true := by
  apply check_from_cache sample ((11,48),13422) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 59 11 49
private theorem check12_5 : sample.check ((11,49),13353) entries=true := by
  apply check_from_cache sample ((11,49),13353) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 59 11 50
private theorem check12_6 : sample.check ((11,50),13224) entries=true := by
  apply check_from_cache sample ((11,50),13224) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 59 11 51
private theorem check12_7 : sample.check ((11,51),13073) entries=true := by
  apply check_from_cache sample ((11,51),13073) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 59 11 52
private theorem check12_8 : sample.check ((11,52),12860) entries=true := by
  apply check_from_cache sample ((11,52),12860) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 59 11 53
private theorem check12_9 : sample.check ((11,53),12622) entries=true := by
  apply check_from_cache sample ((11,53),12622) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 59 11 54
private theorem check12_10 : sample.check ((11,54),12320) entries=true := by
  apply check_from_cache sample ((11,54),12320) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 59 11 55
private theorem check12_11 : sample.check ((11,55),11990) entries=true := by
  apply check_from_cache sample ((11,55),11990) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,44),13360) entries && (sample.check ((11,45),13440) entries && (sample.check ((11,46),13464) entries && (sample.check ((11,47),13472) entries && (sample.check ((11,48),13422) entries && (sample.check ((11,49),13353) entries && (sample.check ((11,50),13224) entries && (sample.check ((11,51),13073) entries && (sample.check ((11,52),12860) entries && (sample.check ((11,53),12622) entries && (sample.check ((11,54),12320) entries && (sample.check ((11,55),11990) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N59
