import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N8
open Cert
abbrev sample : Sample := ⟨8,(1,6),24,84,47,29,1,1⟩
def pathBits : Nat := gridHint% 8 0
def unitBits : Nat := gridHint% 8 1
def triangleBits : Nat := gridHint% 8 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),6),((0,3),10),((0,4),17),((0,5),20),((0,6),23),((0,7),20),((1,3),10),((1,4),16),((1,5),23),((1,6),24),((1,7),23),((2,4),12)]
def group1 : List Entry := [((2,5),18),((2,6),23),((2,7),20),((3,5),12),((3,6),16),((3,7),17),((4,6),10),((4,7),10),((5,7),6)]
def entries : List Entry := group0 ++ group1
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N8
