import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols14_0 : List Nat := columnHints% 35 11 31
private theorem check14_0 : sample.check ((11,31),2412) entries=true := by
  apply check_from_cache sample ((11,31),2412) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 35 11 32
private theorem check14_1 : sample.check ((11,32),2310) entries=true := by
  apply check_from_cache sample ((11,32),2310) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_2 : sample.check ((11,33),2189) entries=true := by decide +kernel
private theorem check14_3 : sample.check ((11,34),2024) entries=true := by decide +kernel
private theorem check14_4 : sample.check ((12,23),2080) entries=true := by decide +kernel
private theorem check14_5 : sample.check ((12,24),2203) entries=true := by decide +kernel
private theorem check14_6 : sample.check ((12,25),2290) entries=true := by decide +kernel
private def cols14_7 : List Nat := columnHints% 35 12 26
private theorem check14_7 : sample.check ((12,26),2368) entries=true := by
  apply check_from_cache sample ((12,26),2368) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 35 12 27
private theorem check14_8 : sample.check ((12,27),2408) entries=true := by
  apply check_from_cache sample ((12,27),2408) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 35 12 28
private theorem check14_9 : sample.check ((12,28),2436) entries=true := by
  apply check_from_cache sample ((12,28),2436) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 35 12 29
private theorem check14_10 : sample.check ((12,29),2424) entries=true := by
  apply check_from_cache sample ((12,29),2424) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_11 : sample.check ((12,30),2397) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,31),2412) entries && (sample.check ((11,32),2310) entries && (sample.check ((11,33),2189) entries && (sample.check ((11,34),2024) entries && (sample.check ((12,23),2080) entries && (sample.check ((12,24),2203) entries && (sample.check ((12,25),2290) entries && (sample.check ((12,26),2368) entries && (sample.check ((12,27),2408) entries && (sample.check ((12,28),2436) entries && (sample.check ((12,29),2424) entries && (sample.check ((12,30),2397) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N35
