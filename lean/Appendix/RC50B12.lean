import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols12_0 : List Nat := columnHints% 50 8 46
private theorem check12_0 : sample.check ((8,46),7329) entries=true := by
  apply check_from_cache sample ((8,46),7329) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 50 8 47
private theorem check12_1 : sample.check ((8,47),7068) entries=true := by
  apply check_from_cache sample ((8,47),7068) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 50 8 48
private theorem check12_2 : sample.check ((8,48),6782) entries=true := by
  apply check_from_cache sample ((8,48),6782) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 50 8 49
private theorem check12_3 : sample.check ((8,49),6440) entries=true := by
  apply check_from_cache sample ((8,49),6440) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 50 9 29
private theorem check12_4 : sample.check ((9,29),6705) entries=true := by
  apply check_from_cache sample ((9,29),6705) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 50 9 30
private theorem check12_5 : sample.check ((9,30),6940) entries=true := by
  apply check_from_cache sample ((9,30),6940) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 50 9 31
private theorem check12_6 : sample.check ((9,31),7175) entries=true := by
  apply check_from_cache sample ((9,31),7175) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 50 9 32
private theorem check12_7 : sample.check ((9,32),7370) entries=true := by
  apply check_from_cache sample ((9,32),7370) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 50 9 33
private theorem check12_8 : sample.check ((9,33),7562) entries=true := by
  apply check_from_cache sample ((9,33),7562) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 50 9 34
private theorem check12_9 : sample.check ((9,34),7712) entries=true := by
  apply check_from_cache sample ((9,34),7712) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 50 9 35
private theorem check12_10 : sample.check ((9,35),7856) entries=true := by
  apply check_from_cache sample ((9,35),7856) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 50 9 36
private theorem check12_11 : sample.check ((9,36),7956) entries=true := by
  apply check_from_cache sample ((9,36),7956) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,46),7329) entries && (sample.check ((8,47),7068) entries && (sample.check ((8,48),6782) entries && (sample.check ((8,49),6440) entries && (sample.check ((9,29),6705) entries && (sample.check ((9,30),6940) entries && (sample.check ((9,31),7175) entries && (sample.check ((9,32),7370) entries && (sample.check ((9,33),7562) entries && (sample.check ((9,34),7712) entries && (sample.check ((9,35),7856) entries && (sample.check ((9,36),7956) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N50
