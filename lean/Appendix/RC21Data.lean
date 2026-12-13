import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N21
open Cert
abbrev sample : Sample := ⟨21,(4,16),555,1540,1106,587,1,8⟩
def pathBits : Nat := gridHint% 21 0
def unitBits : Nat := gridHint% 21 1
def triangleBits : Nat := gridHint% 21 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,14),434),((0,15),448),((0,16),460),((0,17),456),((0,18),447),((1,13),456),((1,14),478),((1,15),499),((1,16),504),((1,17),505),((1,18),488),((1,19),464)]
def group1 : List Entry := [((2,12),449),((2,13),480),((2,14),511),((2,15),526),((2,16),538),((2,17),532),((2,18),520),((2,19),488),((2,20),447),((3,12),452),((3,13),494),((3,14),520)]
def group2 : List Entry := [((3,15),544),((3,16),550),((3,17),551),((3,18),532),((3,19),505),((3,20),456),((4,12),446),((4,13),484),((4,14),521),((4,15),540),((4,16),555),((4,17),550)]
def group3 : List Entry := [((4,18),538),((4,19),504),((4,20),460),((5,13),467),((5,14),500),((5,15),530),((5,16),540),((5,17),544),((5,18),526),((5,19),499),((5,20),448),((6,14),474)]
def group4 : List Entry := [((6,15),500),((6,16),521),((6,17),520),((6,18),511),((6,19),478),((6,20),434),((7,15),467),((7,16),484),((7,17),494),((7,18),480),((7,19),456),((8,16),446)]
def group5 : List Entry := [((8,17),452),((8,18),449)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N21
