import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
abbrev sample : Sample := ⟨22,(4,17),640,1771,1279,684,1,7⟩
def pathBits : Nat := gridHint% 22 0
def unitBits : Nat := gridHint% 22 1
def triangleBits : Nat := gridHint% 22 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,15),504),((0,16),524),((0,17),528),((0,18),528),((0,19),510),((0,20),485),((1,13),503),((1,14),532),((1,15),561),((1,16),574),((1,17),584),((1,18),576)]
def group1 : List Entry := [((1,19),562),((1,20),528),((1,21),485),((2,12),492),((2,13),530),((2,14),569),((2,15),592),((2,16),613),((2,17),616),((2,18),614),((2,19),592),((2,20),562)]
def group2 : List Entry := [((2,21),510),((3,12),496),((3,13),546),((3,14),580),((3,15),613),((3,16),628),((3,17),639),((3,18),630),((3,19),614),((3,20),576),((3,21),528),((4,12),490)]
def group3 : List Entry := [((4,13),536),((4,14),582),((4,15),610),((4,16),635),((4,17),640),((4,18),639),((4,19),616),((4,20),584),((4,21),528),((5,13),518),((5,14),560),((5,15),600)]
def group4 : List Entry := [((5,16),620),((5,17),635),((5,18),628),((5,19),613),((5,20),574),((5,21),524),((6,14),532),((6,15),568),((6,16),600),((6,17),610),((6,18),613),((6,19),592)]
def group5 : List Entry := [((6,20),561),((6,21),504),((7,15),532),((7,16),560),((7,17),582),((7,18),580),((7,19),569),((7,20),532),((8,16),518),((8,17),536),((8,18),546),((8,19),530)]
def group6 : List Entry := [((8,20),503),((9,17),490),((9,18),496),((9,19),492)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N22
