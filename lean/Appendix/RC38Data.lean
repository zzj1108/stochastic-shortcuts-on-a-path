import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
abbrev sample : Sample := ⟨38,(7,30),3498,9139,6995,3641,1,24⟩
def pathBits : Nat := gridHint% 38 0
def unitBits : Nat := gridHint% 38 1
def triangleBits : Nat := gridHint% 38 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((3,29),3278),((3,30),3276),((4,27),3300),((4,28),3350),((4,29),3368),((4,30),3378),((4,31),3354),((4,32),3319),((5,26),3300),((5,27),3371),((5,28),3410),((5,29),3442)]
def group1 : List Entry := [((5,30),3440),((5,31),3428),((5,32),3380),((5,33),3319),((6,26),3339),((6,27),3400),((6,28),3455),((6,29),3476),((6,30),3488),((6,31),3464),((6,32),3428),((6,33),3354)]
def group2 : List Entry := [((7,26),3336),((7,27),3415),((7,28),3460),((7,29),3497),((7,30),3498),((7,31),3488),((7,32),3440),((7,33),3378),((7,34),3276),((8,26),3320),((8,27),3390),((8,28),3453)]
def group3 : List Entry := [((8,29),3480),((8,30),3497),((8,31),3476),((8,32),3442),((8,33),3368),((8,34),3278),((9,27),3354),((9,28),3408),((9,29),3453),((9,30),3460),((9,31),3455),((9,32),3410)]
def group4 : List Entry := [((9,33),3350),((10,27),3280),((10,28),3354),((10,29),3390),((10,30),3415),((10,31),3400),((10,32),3371),((10,33),3300),((11,29),3320),((11,30),3336),((11,31),3339),((11,32),3300)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N38
