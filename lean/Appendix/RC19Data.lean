import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
abbrev sample : Sample := ⟨19,(3,15),406,1140,806,436,11,29⟩
def pathBits : Nat := gridHint% 19 0
def unitBits : Nat := gridHint% 19 1
def triangleBits : Nat := gridHint% 19 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,7),152),((0,8),190),((0,9),220),((0,10),255),((0,11),280),((0,12),307),((0,13),322),((0,14),336),((0,15),336),((0,16),332),((0,17),312),((0,18),285)]
def group1 : List Entry := [((1,6),134),((1,7),177),((1,8),212),((1,9),253),((1,10),284),((1,11),318),((1,12),340),((1,13),362),((1,14),370),((1,15),375),((1,16),364),((1,17),347)]
def group2 : List Entry := [((1,18),312),((2,6),133),((2,7),174),((2,8),222),((2,9),260),((2,10),302),((2,11),332),((2,12),363),((2,13),380),((2,14),395),((2,15),394),((2,16),388)]
def group3 : List Entry := [((2,17),364),((2,18),332),((3,7),160),((3,8),206),((3,9),257),((3,10),296),((3,11),337),((3,12),364),((3,13),390),((3,14),400),((3,15),406),((3,16),394)]
def group4 : List Entry := [((3,17),375),((3,18),336),((4,8),181),((4,9),230),((4,10),282),((4,11),320),((4,12),358),((4,13),380),((4,14),399),((4,15),400),((4,16),395),((4,17),370)]
def group5 : List Entry := [((4,18),336),((5,9),196),((5,10),246),((5,11),297),((5,12),332),((5,13),365),((5,14),380),((5,15),390),((5,16),380),((5,17),362),((5,18),322),((6,9),140)]
def group6 : List Entry := [((6,10),205),((6,11),254),((6,12),302),((6,13),332),((6,14),358),((6,15),364),((6,16),363),((6,17),340),((6,18),307),((7,10),144),((7,11),208),((7,12),254)]
def group7 : List Entry := [((7,13),297),((7,14),320),((7,15),337),((7,16),332),((7,17),318),((7,18),280),((8,11),144),((8,12),205),((8,13),246),((8,14),282),((8,15),296),((8,16),302)]
def group8 : List Entry := [((8,17),284),((8,18),255),((9,12),140),((9,13),196),((9,14),230),((9,15),257),((9,16),260),((9,17),253),((9,18),220),((10,14),181),((10,15),206),((10,16),222)]
def group9 : List Entry := [((10,17),212),((10,18),190),((11,15),160),((11,16),174),((11,17),177),((11,18),152),((12,16),133),((12,17),134)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N19
