import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N13
open Cert
abbrev sample : Sample := ⟨13,(2,10),122,364,238,134,1,2⟩
def pathBits : Nat := gridHint% 13 0
def unitBits : Nat := gridHint% 13 1
def triangleBits : Nat := gridHint% 13 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,2),11),((0,3),20),((0,4),37),((0,5),50),((0,6),68),((0,7),80),((0,8),94),((0,9),100),((0,10),105),((0,11),100),((0,12),91),((1,3),20)]
def group1 : List Entry := [((1,4),36),((1,5),58),((1,6),74),((1,7),93),((1,8),104),((1,9),115),((1,10),116),((1,11),114),((1,12),100),((2,4),27),((2,5),48),((2,6),73)]
def group2 : List Entry := [((2,7),90),((2,8),108),((2,9),116),((2,10),122),((2,11),116),((2,12),105),((3,5),32),((3,6),56),((3,7),82),((3,8),98),((3,9),113),((3,10),116)]
def group3 : List Entry := [((3,11),115),((3,12),100),((4,6),35),((4,7),60),((4,8),85),((4,9),98),((4,10),108),((4,11),104),((4,12),94),((5,7),36),((5,8),60),((5,9),82)]
def group4 : List Entry := [((5,10),90),((5,11),93),((5,12),80),((6,8),35),((6,9),56),((6,10),73),((6,11),74),((6,12),68),((7,9),32),((7,10),48),((7,11),58),((7,12),50)]
def group5 : List Entry := [((8,10),27),((8,11),36),((8,12),37),((9,11),20),((9,12),20),((10,12),11)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N13
