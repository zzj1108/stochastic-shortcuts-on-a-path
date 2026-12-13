import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N12
open Cert
abbrev sample : Sample := ⟨12,(1,9),92,286,184,106,3,5⟩
def pathBits : Nat := gridHint% 12 0
def unitBits : Nat := gridHint% 12 1
def triangleBits : Nat := gridHint% 12 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),10),((0,3),18),((0,4),33),((0,5),44),((0,6),59),((0,7),68),((0,8),78),((0,9),80),((0,10),80),((0,11),70),((1,3),18),((1,4),32)]
def group1 : List Entry := [((1,5),51),((1,6),64),((1,7),79),((1,8),86),((1,9),92),((1,10),88),((1,11),80),((2,4),24),((2,5),42),((2,6),63),((2,7),76),((2,8),89)]
def group2 : List Entry := [((2,9),92),((2,10),92),((2,11),80),((3,5),28),((3,6),48),((3,7),69),((3,8),80),((3,9),89),((3,10),86),((3,11),78),((4,6),30),((4,7),50)]
def group3 : List Entry := [((4,8),69),((4,9),76),((4,10),79),((4,11),68),((5,7),30),((5,8),48),((5,9),63),((5,10),64),((5,11),59),((6,8),28),((6,9),42),((6,10),51)]
def group4 : List Entry := [((6,11),44),((7,9),24),((7,10),32),((7,11),33),((8,10),18),((8,11),18),((9,11),10)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N12
