import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols19_0 : List Nat := columnHints% 57 15 46
private theorem check19_0 : sample.check ((15,46),11860) entries=true := by
  apply check_from_cache sample ((15,46),11860) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 57 15 47
private theorem check19_1 : sample.check ((15,47),11825) entries=true := by
  apply check_from_cache sample ((15,47),11825) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 57 15 48
private theorem check19_2 : sample.check ((15,48),11728) entries=true := by
  apply check_from_cache sample ((15,48),11728) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 57 15 49
private theorem check19_3 : sample.check ((15,49),11608) entries=true := by
  apply check_from_cache sample ((15,49),11608) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 57 15 50
private theorem check19_4 : sample.check ((15,50),11424) entries=true := by
  apply check_from_cache sample ((15,50),11424) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 57 15 51
private theorem check19_5 : sample.check ((15,51),11214) entries=true := by
  apply check_from_cache sample ((15,51),11214) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 57 15 52
private theorem check19_6 : sample.check ((15,52),10938) entries=true := by
  apply check_from_cache sample ((15,52),10938) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_7 : sample.check ((15,53),10633) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((16,38),10668) entries=true := by decide +kernel
private def cols19_9 : List Nat := columnHints% 57 16 39
private theorem check19_9 : sample.check ((16,39),10912) entries=true := by
  apply check_from_cache sample ((16,39),10912) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 57 16 40
private theorem check19_10 : sample.check ((16,40),11146) entries=true := by
  apply check_from_cache sample ((16,40),11146) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 57 16 41
private theorem check19_11 : sample.check ((16,41),11324) entries=true := by
  apply check_from_cache sample ((16,41),11324) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,46),11860) entries && (sample.check ((15,47),11825) entries && (sample.check ((15,48),11728) entries && (sample.check ((15,49),11608) entries && (sample.check ((15,50),11424) entries && (sample.check ((15,51),11214) entries && (sample.check ((15,52),10938) entries && (sample.check ((15,53),10633) entries && (sample.check ((16,38),10668) entries && (sample.check ((16,39),10912) entries && (sample.check ((16,40),11146) entries && (sample.check ((16,41),11324) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N57
