import Appendix.RC46Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private theorem check4_0 : sample.check ((11,33),6061) entries=true := by decide +kernel
private theorem check4_1 : sample.check ((11,34),6138) entries=true := by decide +kernel
private def cols4_2 : List Nat := columnHints% 46 11 35
private theorem check4_2 : sample.check ((11,35),6204) entries=true := by
  apply check_from_cache sample ((11,35),6204) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 46 11 36
private theorem check4_3 : sample.check ((11,36),6224) entries=true := by
  apply check_from_cache sample ((11,36),6224) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 46 11 37
private theorem check4_4 : sample.check ((11,37),6230) entries=true := by
  apply check_from_cache sample ((11,37),6230) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_5 : sample.check ((11,38),6188) entries=true := by decide +kernel
private theorem check4_6 : sample.check ((11,39),6129) entries=true := by decide +kernel
private theorem check4_7 : sample.check ((11,40),6020) entries=true := by decide +kernel
private theorem check4_8 : sample.check ((12,34),6061) entries=true := by decide +kernel
private theorem check4_9 : sample.check ((12,35),6116) entries=true := by decide +kernel
private theorem check4_10 : sample.check ((12,36),6158) entries=true := by decide +kernel
private theorem check4_11 : sample.check ((12,37),6152) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,33),6061) entries && (sample.check ((11,34),6138) entries && (sample.check ((11,35),6204) entries && (sample.check ((11,36),6224) entries && (sample.check ((11,37),6230) entries && (sample.check ((11,38),6188) entries && (sample.check ((11,39),6129) entries && (sample.check ((11,40),6020) entries && (sample.check ((12,34),6061) entries && (sample.check ((12,35),6116) entries && (sample.check ((12,36),6158) entries && (sample.check ((12,37),6152) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N46
