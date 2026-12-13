import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
abbrev sample : Sample := ⟨25,(4,20),956,2600,1911,1005,13,52⟩
def pathBits : Nat := gridHint% 25 0
def unitBits : Nat := gridHint% 25 1
def triangleBits : Nat := gridHint% 25 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,13),574),((0,14),630),((0,15),672),((0,16),716),((0,17),744),((0,18),771),((0,19),780),((0,20),785),((0,21),770),((0,22),748),((0,23),704),((0,24),650)]
def group1 : List Entry := [((1,12),580),((1,13),644),((1,14),694),((1,15),747),((1,16),784),((1,17),821),((1,18),840),((1,19),856),((1,20),852),((1,21),842),((1,22),810),((1,23),769)]
def group2 : List Entry := [((1,24),704),((2,12),621),((2,13),680),((2,14),743),((2,15),790),((2,16),838),((2,17),868),((2,18),896),((2,19),904),((2,20),907),((2,21),888),((2,22),861)]
def group3 : List Entry := [((2,23),810),((2,24),748),((3,11),559),((3,12),628),((3,13),702),((3,14),760),((3,15),820),((3,16),862),((3,17),903),((3,18),924),((3,19),941),((3,20),936)]
def group4 : List Entry := [((3,21),924),((3,22),888),((3,23),842),((3,24),770),((4,12),622),((4,13),692),((4,14),765),((4,15),820),((4,16),875),((4,17),910),((4,18),942),((4,19),952)]
def group5 : List Entry := [((4,20),956),((4,21),936),((4,22),907),((4,23),852),((4,24),785),((5,12),584),((5,13),671),((5,14),740),((5,15),810),((5,16),860),((5,17),908),((5,18),934)]
def group6 : List Entry := [((5,19),955),((5,20),952),((5,21),941),((5,22),904),((5,23),856),((5,24),780),((6,13),620),((6,14),706),((6,15),772),((6,16),837),((6,17),880),((6,18),919)]
def group7 : List Entry := [((6,19),934),((6,20),942),((6,21),924),((6,22),896),((6,23),840),((6,24),771),((7,13),561),((7,14),644),((7,15),727),((7,16),788),((7,17),846),((7,18),880)]
def group8 : List Entry := [((7,19),908),((7,20),910),((7,21),903),((7,22),868),((7,23),821),((7,24),744),((8,14),576),((8,15),656),((8,16),734),((8,17),788),((8,18),837),((8,19),860)]
def group9 : List Entry := [((8,20),875),((8,21),862),((8,22),838),((8,23),784),((8,24),716),((9,15),581),((9,16),656),((9,17),727),((9,18),772),((9,19),810),((9,20),820),((9,21),820)]
def group10 : List Entry := [((9,22),790),((9,23),747),((9,24),672),((10,16),576),((10,17),644),((10,18),706),((10,19),740),((10,20),765),((10,21),760),((10,22),743),((10,23),694),((10,24),630)]
def group11 : List Entry := [((11,17),561),((11,18),620),((11,19),671),((11,20),692),((11,21),702),((11,22),680),((11,23),644),((11,24),574),((12,19),584),((12,20),622),((12,21),628),((12,22),621)]
def group12 : List Entry := [((12,23),580),((13,21),559)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N25
