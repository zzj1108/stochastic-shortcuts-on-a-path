import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
abbrev sample : Sample := ⟨15,(2,12),191,560,380,207,1,2⟩
def pathBits : Nat := gridHint% 15 0
def unitBits : Nat := gridHint% 15 1
def triangleBits : Nat := gridHint% 15 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),13),((0,3),24),((0,4),45),((0,5),62),((0,6),86),((0,7),104),((0,8),126),((0,9),140),((0,10),155),((0,11),160),((0,12),163),((0,13),154)]
def group1 : List Entry := [((0,14),140),((1,3),24),((1,4),44),((1,5),72),((1,6),94),((1,7),121),((1,8),140),((1,9),161),((1,10),172),((1,11),182),((1,12),180),((1,13),174)]
def group2 : List Entry := [((1,14),154),((2,4),33),((2,5),60),((2,6),93),((2,7),118),((2,8),146),((2,9),164),((2,10),182),((2,11),188),((2,12),191),((2,13),180),((2,14),163)]
def group3 : List Entry := [((3,5),40),((3,6),72),((3,7),108),((3,8),134),((3,9),161),((3,10),176),((3,11),189),((3,12),188),((3,13),182),((3,14),160),((4,6),45),((4,7),80)]
def group4 : List Entry := [((4,8),117),((4,9),142),((4,10),166),((4,11),176),((4,12),182),((4,13),172),((4,14),155),((5,7),48),((5,8),84),((5,9),120),((5,10),142),((5,11),161)]
def group5 : List Entry := [((5,12),164),((5,13),161),((5,14),140),((6,8),49),((6,9),84),((6,10),117),((6,11),134),((6,12),146),((6,13),140),((6,14),126),((7,9),48),((7,10),80)]
def group6 : List Entry := [((7,11),108),((7,12),118),((7,13),121),((7,14),104),((8,10),45),((8,11),72),((8,12),93),((8,13),94),((8,14),86),((9,11),40),((9,12),60),((9,13),72)]
def group7 : List Entry := [((9,14),62),((10,12),33),((10,13),44),((10,14),45),((11,13),24),((11,14),24),((12,14),13)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N15
