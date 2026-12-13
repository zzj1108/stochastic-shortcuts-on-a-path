import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols12_0 : List Nat := columnHints% 57 11 37
private theorem check12_0 : sample.check ((11,37),11114) entries=true := by
  apply check_from_cache sample ((11,37),11114) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 57 11 38
private theorem check12_1 : sample.check ((11,38),11336) entries=true := by
  apply check_from_cache sample ((11,38),11336) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 57 11 39
private theorem check12_2 : sample.check ((11,39),11552) entries=true := by
  apply check_from_cache sample ((11,39),11552) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 57 11 40
private theorem check12_3 : sample.check ((11,40),11718) entries=true := by
  apply check_from_cache sample ((11,40),11718) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 57 11 41
private theorem check12_4 : sample.check ((11,41),11875) entries=true := by
  apply check_from_cache sample ((11,41),11875) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 57 11 42
private theorem check12_5 : sample.check ((11,42),11980) entries=true := by
  apply check_from_cache sample ((11,42),11980) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 57 11 43
private theorem check12_6 : sample.check ((11,43),12073) entries=true := by
  apply check_from_cache sample ((11,43),12073) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 57 11 44
private theorem check12_7 : sample.check ((11,44),12112) entries=true := by
  apply check_from_cache sample ((11,44),12112) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 57 11 45
private theorem check12_8 : sample.check ((11,45),12136) entries=true := by
  apply check_from_cache sample ((11,45),12136) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 57 11 46
private theorem check12_9 : sample.check ((11,46),12104) entries=true := by
  apply check_from_cache sample ((11,46),12104) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 57 11 47
private theorem check12_10 : sample.check ((11,47),12054) entries=true := by
  apply check_from_cache sample ((11,47),12054) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 57 11 48
private theorem check12_11 : sample.check ((11,48),11946) entries=true := by
  apply check_from_cache sample ((11,48),11946) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,37),11114) entries && (sample.check ((11,38),11336) entries && (sample.check ((11,39),11552) entries && (sample.check ((11,40),11718) entries && (sample.check ((11,41),11875) entries && (sample.check ((11,42),11980) entries && (sample.check ((11,43),12073) entries && (sample.check ((11,44),12112) entries && (sample.check ((11,45),12136) entries && (sample.check ((11,46),12104) entries && (sample.check ((11,47),12054) entries && (sample.check ((11,48),11946) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N57
