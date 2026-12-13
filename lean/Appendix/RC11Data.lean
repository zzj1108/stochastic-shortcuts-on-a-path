import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N11
open Cert
abbrev sample : Sample := ⟨11,(2,8),70,220,139,78,1,2⟩
def pathBits : Nat := gridHint% 11 0
def unitBits : Nat := gridHint% 11 1
def triangleBits : Nat := gridHint% 11 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),9),((0,3),16),((0,4),29),((0,5),38),((0,6),50),((0,7),56),((0,8),62),((0,9),60),((0,10),55),((1,3),16),((1,4),28),((1,5),44)]
def group1 : List Entry := [((1,6),54),((1,7),65),((1,8),68),((1,9),69),((1,10),60),((2,4),21),((2,5),36),((2,6),53),((2,7),62),((2,8),70),((2,9),68),((2,10),62)]
def group2 : List Entry := [((3,5),24),((3,6),40),((3,7),56),((3,8),62),((3,9),65),((3,10),56),((4,6),25),((4,7),40),((4,8),53),((4,9),54),((4,10),50),((5,7),24)]
def group3 : List Entry := [((5,8),36),((5,9),44),((5,10),38),((6,8),21),((6,9),28),((6,10),29),((7,9),16),((7,10),16),((8,10),9)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N11
