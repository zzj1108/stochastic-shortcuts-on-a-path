import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
abbrev sample : Sample := ⟨18,(3,14),340,969,678,370,3,19⟩
def pathBits : Nat := gridHint% 18 0
def unitBits : Nat := gridHint% 18 1
def triangleBits : Nat := gridHint% 18 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,11),250),((0,12),271),((0,13),280),((0,14),287),((0,15),280),((0,16),268),((1,10),256),((1,11),284),((1,12),300),((1,13),315),((1,14),316),((1,15),313)]
def group1 : List Entry := [((1,16),294),((1,17),268),((2,10),272),((2,11),296),((2,12),320),((2,13),330),((2,14),337),((2,15),328),((2,16),313),((2,17),280),((3,10),266),((3,11),300)]
def group2 : List Entry := [((3,12),320),((3,13),338),((3,14),340),((3,15),337),((3,16),316),((3,17),287),((4,10),253),((4,11),284),((4,12),314),((4,13),328),((4,14),338),((4,15),330)]
def group3 : List Entry := [((4,16),315),((4,17),280),((5,11),263),((5,12),290),((5,13),314),((5,14),320),((5,15),320),((5,16),300),((5,17),271),((6,12),263),((6,13),284),((6,14),300)]
def group4 : List Entry := [((6,15),296),((6,16),284),((6,17),250),((7,13),253),((7,14),266),((7,15),272),((7,16),256)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N18
