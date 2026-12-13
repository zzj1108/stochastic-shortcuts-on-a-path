import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
abbrev sample : Sample := ⟨46,(9,36),6292,16215,12583,6499,1,35⟩
def pathBits : Nat := gridHint% 46 0
def unitBits : Nat := gridHint% 46 1
def triangleBits : Nat := gridHint% 46 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((5,34),6020),((5,35),6065),((5,36),6070),((5,37),6064),((5,38),6016),((6,33),6058),((6,34),6129),((6,35),6160),((6,36),6181),((6,37),6160),((6,38),6126),((6,39),6048)]
def group1 : List Entry := [((7,32),6032),((7,33),6130),((7,34),6188),((7,35),6237),((7,36),6244),((7,37),6239),((7,38),6190),((7,39),6126),((7,40),6016),((8,32),6066),((8,33),6152),((8,34),6230)]
def group2 : List Entry := [((8,35),6266),((8,36),6291),((8,37),6272),((8,38),6239),((8,39),6160),((8,40),6064),((9,32),6050),((9,33),6158),((9,34),6224),((9,35),6280),((9,36),6292),((9,37),6291)]
def group3 : List Entry := [((9,38),6244),((9,39),6181),((9,40),6070),((10,32),6019),((10,33),6116),((10,34),6204),((10,35),6248),((10,36),6280),((10,37),6266),((10,38),6237),((10,39),6160),((10,40),6065)]
def group4 : List Entry := [((11,33),6061),((11,34),6138),((11,35),6204),((11,36),6224),((11,37),6230),((11,38),6188),((11,39),6129),((11,40),6020),((12,34),6061),((12,35),6116),((12,36),6158),((12,37),6152)]
def group5 : List Entry := [((12,38),6130),((12,39),6058),((13,35),6019),((13,36),6050),((13,37),6066),((13,38),6032)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N46
