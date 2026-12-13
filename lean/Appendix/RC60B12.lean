import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols12_0 : List Nat := columnHints% 60 11 49
private theorem check12_0 : sample.check ((11,49),14121) entries=true := by
  apply check_from_cache sample ((11,49),14121) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 60 11 50
private theorem check12_1 : sample.check ((11,50),14022) entries=true := by
  apply check_from_cache sample ((11,50),14022) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 60 11 51
private theorem check12_2 : sample.check ((11,51),13902) entries=true := by
  apply check_from_cache sample ((11,51),13902) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 60 11 52
private theorem check12_3 : sample.check ((11,52),13720) entries=true := by
  apply check_from_cache sample ((11,52),13720) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 60 11 53
private theorem check12_4 : sample.check ((11,53),13514) entries=true := by
  apply check_from_cache sample ((11,53),13514) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 60 11 54
private theorem check12_5 : sample.check ((11,54),13244) entries=true := by
  apply check_from_cache sample ((11,54),13244) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 60 11 55
private theorem check12_6 : sample.check ((11,55),12947) entries=true := by
  apply check_from_cache sample ((11,55),12947) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 60 11 56
private theorem check12_7 : sample.check ((11,56),12584) entries=true := by
  apply check_from_cache sample ((11,56),12584) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 60 12 37
private theorem check12_8 : sample.check ((12,37),12368) entries=true := by
  apply check_from_cache sample ((12,37),12368) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 60 12 38
private theorem check12_9 : sample.check ((12,38),12696) entries=true := by
  apply check_from_cache sample ((12,38),12696) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 60 12 39
private theorem check12_10 : sample.check ((12,39),12974) entries=true := by
  apply check_from_cache sample ((12,39),12974) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 60 12 40
private theorem check12_11 : sample.check ((12,40),13247) entries=true := by
  apply check_from_cache sample ((12,40),13247) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,49),14121) entries && (sample.check ((11,50),14022) entries && (sample.check ((11,51),13902) entries && (sample.check ((11,52),13720) entries && (sample.check ((11,53),13514) entries && (sample.check ((11,54),13244) entries && (sample.check ((11,55),12947) entries && (sample.check ((11,56),12584) entries && (sample.check ((12,37),12368) entries && (sample.check ((12,38),12696) entries && (sample.check ((12,39),12974) entries && (sample.check ((12,40),13247) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N60
