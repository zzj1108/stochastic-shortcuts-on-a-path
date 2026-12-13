import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
abbrev sample : Sample := ⟨14,(2,10),152,455,304,173,4,5⟩
def pathBits : Nat := gridHint% 14 0
def unitBits : Nat := gridHint% 14 1
def triangleBits : Nat := gridHint% 14 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),12),((0,3),22),((0,4),41),((0,5),56),((0,6),77),((0,7),92),((0,8),110),((0,9),120),((0,10),130),((0,11),130),((0,12),127),((0,13),112)]
def group1 : List Entry := [((1,3),22),((1,4),40),((1,5),65),((1,6),84),((1,7),107),((1,8),122),((1,9),138),((1,10),144),((1,11),148),((1,12),140),((1,13),127),((2,4),30)]
def group2 : List Entry := [((2,5),54),((2,6),83),((2,7),104),((2,8),127),((2,9),140),((2,10),152),((2,11),152),((2,12),148),((2,13),130),((3,5),36),((3,6),64),((3,7),95)]
def group3 : List Entry := [((3,8),116),((3,9),137),((3,10),146),((3,11),152),((3,12),144),((3,13),130),((4,6),40),((4,7),70),((4,8),101),((4,9),120),((4,10),137),((4,11),140)]
def group4 : List Entry := [((4,12),138),((4,13),120),((5,7),42),((5,8),72),((5,9),101),((5,10),116),((5,11),127),((5,12),122),((5,13),110),((6,8),42),((6,9),70),((6,10),95)]
def group5 : List Entry := [((6,11),104),((6,12),107),((6,13),92),((7,9),40),((7,10),64),((7,11),83),((7,12),84),((7,13),77),((8,10),36),((8,11),54),((8,12),65),((8,13),56)]
def group6 : List Entry := [((9,11),30),((9,12),40),((9,13),41),((10,12),22),((10,13),22),((11,13),12)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N14
