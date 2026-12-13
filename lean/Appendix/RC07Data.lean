import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N7
open Cert
abbrev sample : Sample := ⟨7,(1,5),16,56,30,19,3,1⟩
def pathBits : Nat := gridHint% 7 0
def unitBits : Nat := gridHint% 7 1
def triangleBits : Nat := gridHint% 7 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),5),((0,3),8),((0,4),13),((0,5),14),((0,6),14),((1,3),8),((1,4),12),((1,5),16),((1,6),14),((2,4),9),((2,5),12),((2,6),13)]
def group1 : List Entry := [((3,5),8),((3,6),8),((4,6),5)]
def entries : List Entry := group0 ++ group1
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N7
