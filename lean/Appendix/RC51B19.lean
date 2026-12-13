import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private theorem check19_0 : sample.check ((15,47),7499) entries=true := by decide +kernel
private theorem check19_1 : sample.check ((16,34),7229) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((16,35),7440) entries=true := by decide +kernel
private theorem check19_3 : sample.check ((16,36),7641) entries=true := by decide +kernel
private def cols19_4 : List Nat := columnHints% 51 16 37
private theorem check19_4 : sample.check ((16,37),7790) entries=true := by
  apply check_from_cache sample ((16,37),7790) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 51 16 38
private theorem check19_5 : sample.check ((16,38),7926) entries=true := by
  apply check_from_cache sample ((16,38),7926) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 51 16 39
private theorem check19_6 : sample.check ((16,39),8008) entries=true := by
  apply check_from_cache sample ((16,39),8008) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 51 16 40
private theorem check19_7 : sample.check ((16,40),8074) entries=true := by
  apply check_from_cache sample ((16,40),8074) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 51 16 41
private theorem check19_8 : sample.check ((16,41),8084) entries=true := by
  apply check_from_cache sample ((16,41),8084) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 51 16 42
private theorem check19_9 : sample.check ((16,42),8075) entries=true := by
  apply check_from_cache sample ((16,42),8075) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 51 16 43
private theorem check19_10 : sample.check ((16,43),8008) entries=true := by
  apply check_from_cache sample ((16,43),8008) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_11 : sample.check ((16,44),7919) entries=true := by decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,47),7499) entries && (sample.check ((16,34),7229) entries && (sample.check ((16,35),7440) entries && (sample.check ((16,36),7641) entries && (sample.check ((16,37),7790) entries && (sample.check ((16,38),7926) entries && (sample.check ((16,39),8008) entries && (sample.check ((16,40),8074) entries && (sample.check ((16,41),8084) entries && (sample.check ((16,42),8075) entries && (sample.check ((16,43),8008) entries && (sample.check ((16,44),7919) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N51
