import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N9
open Cert
abbrev sample : Sample := ⟨9,(1,7),37,120,71,42,5,3⟩
def pathBits : Nat := gridHint% 9 0
def unitBits : Nat := gridHint% 9 1
def triangleBits : Nat := gridHint% 9 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),7),((0,3),12),((0,4),21),((0,5),26),((0,6),32),((0,7),32),((0,8),30),((1,3),12),((1,4),20),((1,5),30),((1,6),34),((1,7),37)]
def group1 : List Entry := [((1,8),32),((2,4),15),((2,5),24),((2,6),33),((2,7),34),((2,8),32),((3,5),16),((3,6),24),((3,7),30),((3,8),26),((4,6),15),((4,7),20)]
def group2 : List Entry := [((4,8),21),((5,7),12),((5,8),12),((6,8),7)]
def entries : List Entry := group0 ++ group1 ++ group2
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N9
