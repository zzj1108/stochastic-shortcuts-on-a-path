import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols9_0 : List Nat := columnHints% 25 8 20
private theorem check9_0 : sample.check ((8,20),875) entries=true := by
  apply check_from_cache sample ((8,20),875) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 25 8 21
private theorem check9_1 : sample.check ((8,21),862) entries=true := by
  apply check_from_cache sample ((8,21),862) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 25 8 22
private theorem check9_2 : sample.check ((8,22),838) entries=true := by
  apply check_from_cache sample ((8,22),838) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 25 8 23
private theorem check9_3 : sample.check ((8,23),784) entries=true := by
  apply check_from_cache sample ((8,23),784) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 25 8 24
private theorem check9_4 : sample.check ((8,24),716) entries=true := by
  apply check_from_cache sample ((8,24),716) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_5 : sample.check ((9,15),581) entries=true := by decide +kernel
private theorem check9_6 : sample.check ((9,16),656) entries=true := by decide +kernel
private def cols9_7 : List Nat := columnHints% 25 9 17
private theorem check9_7 : sample.check ((9,17),727) entries=true := by
  apply check_from_cache sample ((9,17),727) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 25 9 18
private theorem check9_8 : sample.check ((9,18),772) entries=true := by
  apply check_from_cache sample ((9,18),772) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 25 9 19
private theorem check9_9 : sample.check ((9,19),810) entries=true := by
  apply check_from_cache sample ((9,19),810) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 25 9 20
private theorem check9_10 : sample.check ((9,20),820) entries=true := by
  apply check_from_cache sample ((9,20),820) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 25 9 21
private theorem check9_11 : sample.check ((9,21),820) entries=true := by
  apply check_from_cache sample ((9,21),820) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,20),875) entries && (sample.check ((8,21),862) entries && (sample.check ((8,22),838) entries && (sample.check ((8,23),784) entries && (sample.check ((8,24),716) entries && (sample.check ((9,15),581) entries && (sample.check ((9,16),656) entries && (sample.check ((9,17),727) entries && (sample.check ((9,18),772) entries && (sample.check ((9,19),810) entries && (sample.check ((9,20),820) entries && (sample.check ((9,21),820) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N25
