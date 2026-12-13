import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
abbrev sample : Sample := ⟨23,(4,18),740,2024,1470,785,13,47⟩
def pathBits : Nat := gridHint% 23 0
def unitBits : Nat := gridHint% 23 1
def triangleBits : Nat := gridHint% 23 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,11),400),((0,12),451),((0,13),490),((0,14),532),((0,15),560),((0,16),588),((0,17),600),((0,18),609),((0,19),600),((0,20),585),((0,21),550),((0,22),506)]
def group1 : List Entry := [((1,10),396),((1,11),454),((1,12),500),((1,13),550),((1,14),586),((1,15),623),((1,16),644),((1,17),663),((1,18),664),((1,19),660),((1,20),636),((1,21),604)]
def group2 : List Entry := [((1,22),550),((2,10),422),((2,11),476),((2,12),535),((2,13),580),((2,14),627),((2,15),658),((2,16),688),((2,17),700),((2,18),708),((2,19),696),((2,20),677)]
def group3 : List Entry := [((2,21),636),((2,22),585),((3,10),416),((3,11),485),((3,12),540),((3,13),598),((3,14),640),((3,15),682),((3,16),706),((3,17),727),((3,18),728),((3,19),723)]
def group4 : List Entry := [((3,20),696),((3,21),660),((3,22),600),((4,10),398),((4,11),464),((4,12),534),((4,13),588),((4,14),643),((4,15),680),((4,16),715),((4,17),730),((4,18),740)]
def group5 : List Entry := [((4,19),728),((4,20),708),((4,21),664),((4,22),609),((5,11),433),((5,12),500),((5,13),569),((5,14),620),((5,15),670),((5,16),700),((5,17),726),((5,18),730)]
def group6 : List Entry := [((5,19),727),((5,20),700),((5,21),663),((5,22),600),((6,12),458),((6,13),524),((6,14),590),((6,15),636),((6,16),679),((6,17),700),((6,18),715),((6,19),706)]
def group7 : List Entry := [((6,20),688),((6,21),644),((6,22),588),((7,12),390),((7,13),473),((7,14),536),((7,15),597),((7,16),636),((7,17),670),((7,18),680),((7,19),682),((7,20),658)]
def group8 : List Entry := [((7,21),623),((7,22),560),((8,13),398),((8,14),478),((8,15),536),((8,16),590),((8,17),620),((8,18),643),((8,19),640),((8,20),627),((8,21),586),((8,22),532)]
def group9 : List Entry := [((9,14),398),((9,15),473),((9,16),524),((9,17),569),((9,18),588),((9,19),598),((9,20),580),((9,21),550),((9,22),490),((10,15),390),((10,16),458),((10,17),500)]
def group10 : List Entry := [((10,18),534),((10,19),540),((10,20),535),((10,21),500),((10,22),451),((11,17),433),((11,18),464),((11,19),485),((11,20),476),((11,21),454),((11,22),400),((12,18),398)]
def group11 : List Entry := [((12,19),416),((12,20),422),((12,21),396)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N23
