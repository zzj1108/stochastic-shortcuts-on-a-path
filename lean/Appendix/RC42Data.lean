import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
abbrev sample : Sample := ⟨42,(8,33),4760,12341,9514,4934,6,148⟩
def pathBits : Nat := gridHint% 42 0
def unitBits : Nat := gridHint% 42 1
def triangleBits : Nat := gridHint% 42 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((4,30),4454),((4,31),4498),((4,32),4535),((4,33),4536),((4,34),4527),((4,35),4480),((5,29),4478),((5,30),4544),((5,31),4604),((5,32),4628),((5,33),4643),((5,34),4620)]
def group1 : List Entry := [((5,35),4585),((5,36),4510),((6,29),4532),((6,30),4616),((6,31),4664),((6,32),4704),((6,33),4706),((6,34),4697),((6,35),4648),((6,36),4585),((6,37),4480),((7,28),4460)]
def group2 : List Entry := [((7,29),4569),((7,30),4642),((7,31),4708),((7,32),4736),((7,33),4754),((7,34),4732),((7,35),4697),((7,36),4620),((7,37),4527),((8,28),4461),((8,29),4560),((8,30),4653)]
def group3 : List Entry := [((8,31),4708),((8,32),4754),((8,33),4760),((8,34),4754),((8,35),4706),((8,36),4643),((8,37),4536),((9,29),4537),((9,30),4620),((9,31),4695),((9,32),4730),((9,33),4754)]
def group4 : List Entry := [((9,34),4736),((9,35),4704),((9,36),4628),((9,37),4535),((10,29),4470),((10,30),4575),((10,31),4640),((10,32),4695),((10,33),4708),((10,34),4708),((10,35),4664),((10,36),4604)]
def group5 : List Entry := [((10,37),4498),((11,30),4488),((11,31),4575),((11,32),4620),((11,33),4653),((11,34),4642),((11,35),4616),((11,36),4544),((11,37),4454),((12,31),4470),((12,32),4537),((12,33),4560)]
def group6 : List Entry := [((12,34),4569),((12,35),4532),((12,36),4478),((13,33),4461),((13,34),4460)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N42
