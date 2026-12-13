import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols19_0 : List Nat := columnHints% 58 14 38
private theorem check19_0 : sample.check ((14,38),11520) entries=true := by
  apply check_from_cache sample ((14,38),11520) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 58 14 39
private theorem check19_1 : sample.check ((14,39),11768) entries=true := by
  apply check_from_cache sample ((14,39),11768) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 58 14 40
private theorem check19_2 : sample.check ((14,40),12008) entries=true := by
  apply check_from_cache sample ((14,40),12008) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 58 14 41
private theorem check19_3 : sample.check ((14,41),12194) entries=true := by
  apply check_from_cache sample ((14,41),12194) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 58 14 42
private theorem check19_4 : sample.check ((14,42),12369) entries=true := by
  apply check_from_cache sample ((14,42),12369) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 58 14 43
private theorem check19_5 : sample.check ((14,43),12488) entries=true := by
  apply check_from_cache sample ((14,43),12488) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 58 14 44
private theorem check19_6 : sample.check ((14,44),12593) entries=true := by
  apply check_from_cache sample ((14,44),12593) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 58 14 45
private theorem check19_7 : sample.check ((14,45),12640) entries=true := by
  apply check_from_cache sample ((14,45),12640) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 58 14 46
private theorem check19_8 : sample.check ((14,46),12670) entries=true := by
  apply check_from_cache sample ((14,46),12670) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 58 14 47
private theorem check19_9 : sample.check ((14,47),12640) entries=true := by
  apply check_from_cache sample ((14,47),12640) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 58 14 48
private theorem check19_10 : sample.check ((14,48),12590) entries=true := by
  apply check_from_cache sample ((14,48),12590) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 58 14 49
private theorem check19_11 : sample.check ((14,49),12478) entries=true := by
  apply check_from_cache sample ((14,49),12478) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,38),11520) entries && (sample.check ((14,39),11768) entries && (sample.check ((14,40),12008) entries && (sample.check ((14,41),12194) entries && (sample.check ((14,42),12369) entries && (sample.check ((14,43),12488) entries && (sample.check ((14,44),12593) entries && (sample.check ((14,45),12640) entries && (sample.check ((14,46),12670) entries && (sample.check ((14,47),12640) entries && (sample.check ((14,48),12590) entries && (sample.check ((14,49),12478) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N58
