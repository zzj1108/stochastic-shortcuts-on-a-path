import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols14_0 : List Nat := columnHints% 48 12 38
private theorem check14_0 : sample.check ((12,38),7068) entries=true := by
  apply check_from_cache sample ((12,38),7068) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 48 12 39
private theorem check14_1 : sample.check ((12,39),7046) entries=true := by
  apply check_from_cache sample ((12,39),7046) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 48 12 40
private theorem check14_2 : sample.check ((12,40),7007) entries=true := by
  apply check_from_cache sample ((12,40),7007) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 48 12 41
private theorem check14_3 : sample.check ((12,41),6916) entries=true := by
  apply check_from_cache sample ((12,41),6916) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 48 12 42
private theorem check14_4 : sample.check ((12,42),6805) entries=true := by
  apply check_from_cache sample ((12,42),6805) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 48 12 43
private theorem check14_5 : sample.check ((12,43),6640) entries=true := by
  apply check_from_cache sample ((12,43),6640) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 48 12 44
private theorem check14_6 : sample.check ((12,44),6452) entries=true := by
  apply check_from_cache sample ((12,44),6452) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_7 : sample.check ((12,45),6208) entries=true := by decide +kernel
private theorem check14_8 : sample.check ((13,31),6170) entries=true := by decide +kernel
private def cols14_9 : List Nat := columnHints% 48 13 32
private theorem check14_9 : sample.check ((13,32),6360) entries=true := by
  apply check_from_cache sample ((13,32),6360) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 48 13 33
private theorem check14_10 : sample.check ((13,33),6543) entries=true := by
  apply check_from_cache sample ((13,33),6543) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 48 13 34
private theorem check14_11 : sample.check ((13,34),6680) entries=true := by
  apply check_from_cache sample ((13,34),6680) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,38),7068) entries && (sample.check ((12,39),7046) entries && (sample.check ((12,40),7007) entries && (sample.check ((12,41),6916) entries && (sample.check ((12,42),6805) entries && (sample.check ((12,43),6640) entries && (sample.check ((12,44),6452) entries && (sample.check ((12,45),6208) entries && (sample.check ((13,31),6170) entries && (sample.check ((13,32),6360) entries && (sample.check ((13,33),6543) entries && (sample.check ((13,34),6680) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N48
