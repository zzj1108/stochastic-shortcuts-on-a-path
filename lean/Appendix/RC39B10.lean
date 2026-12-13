import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private theorem check10_0 : sample.check ((12,28),3412) entries=true := by decide +kernel
private theorem check10_1 : sample.check ((12,29),3480) entries=true := by decide +kernel
private def cols10_2 : List Nat := columnHints% 39 12 30
private theorem check10_2 : sample.check ((12,30),3537) entries=true := by
  apply check_from_cache sample ((12,30),3537) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 39 12 31
private theorem check10_3 : sample.check ((12,31),3552) entries=true := by
  apply check_from_cache sample ((12,31),3552) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 39 12 32
private theorem check10_4 : sample.check ((12,32),3553) entries=true := by
  apply check_from_cache sample ((12,32),3553) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_5 : sample.check ((12,33),3510) entries=true := by decide +kernel
private theorem check10_6 : sample.check ((12,34),3450) entries=true := by decide +kernel
private theorem check10_7 : sample.check ((12,35),3344) entries=true := by decide +kernel
private theorem check10_8 : sample.check ((13,28),3276) entries=true := by decide +kernel
private theorem check10_9 : sample.check ((13,29),3367) entries=true := by decide +kernel
private theorem check10_10 : sample.check ((13,30),3416) entries=true := by decide +kernel
private theorem check10_11 : sample.check ((13,31),3452) entries=true := by decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,28),3412) entries && (sample.check ((12,29),3480) entries && (sample.check ((12,30),3537) entries && (sample.check ((12,31),3552) entries && (sample.check ((12,32),3553) entries && (sample.check ((12,33),3510) entries && (sample.check ((12,34),3450) entries && (sample.check ((12,35),3344) entries && (sample.check ((13,28),3276) entries && (sample.check ((13,29),3367) entries && (sample.check ((13,30),3416) entries && (sample.check ((13,31),3452) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N39
