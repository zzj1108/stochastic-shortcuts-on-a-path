import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N10
open Cert
abbrev sample : Sample := ⟨10,(1,7),51,165,102,61,7,3⟩
def pathBits : Nat := gridHint% 10 0
def unitBits : Nat := gridHint% 10 1
def triangleBits : Nat := gridHint% 10 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),8),((0,3),14),((0,4),25),((0,5),32),((0,6),41),((0,7),44),((0,8),46),((0,9),40),((1,3),14),((1,4),24),((1,5),37),((1,6),44)]
def group1 : List Entry := [((1,7),51),((1,8),50),((1,9),46),((2,4),18),((2,5),30),((2,6),43),((2,7),48),((2,8),51),((2,9),44),((3,5),20),((3,6),32),((3,7),43)]
def group2 : List Entry := [((3,8),44),((3,9),41),((4,6),20),((4,7),30),((4,8),37),((4,9),32),((5,7),18),((5,8),24),((5,9),25),((6,8),14),((6,9),14),((7,9),8)]
def entries : List Entry := group0 ++ group1 ++ group2
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N10
