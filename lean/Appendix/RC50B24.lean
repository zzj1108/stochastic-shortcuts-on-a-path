import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols24_0 : List Nat := columnHints% 50 16 37
private theorem check24_0 : sample.check ((16,37),7360) entries=true := by
  apply check_from_cache sample ((16,37),7360) cols24_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_1 : List Nat := columnHints% 50 16 38
private theorem check24_1 : sample.check ((16,38),7469) entries=true := by
  apply check_from_cache sample ((16,38),7469) cols24_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_2 : List Nat := columnHints% 50 16 39
private theorem check24_2 : sample.check ((16,39),7524) entries=true := by
  apply check_from_cache sample ((16,39),7524) cols24_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_3 : List Nat := columnHints% 50 16 40
private theorem check24_3 : sample.check ((16,40),7562) entries=true := by
  apply check_from_cache sample ((16,40),7562) cols24_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_4 : List Nat := columnHints% 50 16 41
private theorem check24_4 : sample.check ((16,41),7544) entries=true := by
  apply check_from_cache sample ((16,41),7544) cols24_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_5 : List Nat := columnHints% 50 16 42
private theorem check24_5 : sample.check ((16,42),7506) entries=true := by
  apply check_from_cache sample ((16,42),7506) cols24_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_6 : List Nat := columnHints% 50 16 43
private theorem check24_6 : sample.check ((16,43),7410) entries=true := by
  apply check_from_cache sample ((16,43),7410) cols24_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_7 : List Nat := columnHints% 50 16 44
private theorem check24_7 : sample.check ((16,44),7291) entries=true := by
  apply check_from_cache sample ((16,44),7291) cols24_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check24_8 : sample.check ((16,45),7112) entries=true := by decide +kernel
private theorem check24_9 : sample.check ((16,46),6907) entries=true := by decide +kernel
private theorem check24_10 : sample.check ((16,47),6640) entries=true := by decide +kernel
private theorem check24_11 : sample.check ((17,34),6624) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,37),7360) entries && (sample.check ((16,38),7469) entries && (sample.check ((16,39),7524) entries && (sample.check ((16,40),7562) entries && (sample.check ((16,41),7544) entries && (sample.check ((16,42),7506) entries && (sample.check ((16,43),7410) entries && (sample.check ((16,44),7291) entries && (sample.check ((16,45),7112) entries && (sample.check ((16,46),6907) entries && (sample.check ((16,47),6640) entries && (sample.check ((17,34),6624) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N50
