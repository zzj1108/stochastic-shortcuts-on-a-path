import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
abbrev sample : Sample := ⟨16,(2,12),234,680,468,261,10,15⟩
def pathBits : Nat := gridHint% 16 0
def unitBits : Nat := gridHint% 16 1
def triangleBits : Nat := gridHint% 16 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),14),((0,3),26),((0,4),49),((0,5),68),((0,6),95),((0,7),116),((0,8),142),((0,9),160),((0,10),180),((0,11),190),((0,12),199),((0,13),196)]
def group1 : List Entry := [((0,14),189),((0,15),168),((1,3),26),((1,4),48),((1,5),79),((1,6),104),((1,7),135),((1,8),158),((1,9),184),((1,10),200),((1,11),216),((1,12),220)]
def group2 : List Entry := [((1,13),221),((1,14),208),((1,15),189),((2,4),36),((2,5),66),((2,6),103),((2,7),132),((2,8),165),((2,9),188),((2,10),212),((2,11),224),((2,12),234)]
def group3 : List Entry := [((2,13),230),((2,14),221),((2,15),196),((3,5),44),((3,6),80),((3,7),121),((3,8),152),((3,9),185),((3,10),206),((3,11),226),((3,12),232),((3,13),234)]
def group4 : List Entry := [((3,14),220),((3,15),199),((4,6),50),((4,7),90),((4,8),133),((4,9),164),((4,10),195),((4,11),212),((4,12),226),((4,13),224),((4,14),216),((4,15),190)]
def group5 : List Entry := [((5,7),54),((5,8),96),((5,9),139),((5,10),168),((5,11),195),((5,12),206),((5,13),212),((5,14),200),((5,15),180),((6,8),56),((6,9),98),((6,10),139)]
def group6 : List Entry := [((6,11),164),((6,12),185),((6,13),188),((6,14),184),((6,15),160),((7,9),56),((7,10),96),((7,11),133),((7,12),152),((7,13),165),((7,14),158),((7,15),142)]
def group7 : List Entry := [((8,10),54),((8,11),90),((8,12),121),((8,13),132),((8,14),135),((8,15),116),((9,11),50),((9,12),80),((9,13),103),((9,14),104),((9,15),95),((10,12),44)]
def group8 : List Entry := [((10,13),66),((10,14),79),((10,15),68),((11,13),36),((11,14),48),((11,15),49),((12,14),26),((12,15),26),((13,15),14)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N16
