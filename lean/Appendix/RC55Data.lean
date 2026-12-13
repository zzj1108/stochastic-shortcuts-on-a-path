import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
abbrev sample : Sample := ⟨55,(11,43),10879,27720,21744,11121,1,55⟩
def pathBits : Nat := gridHint% 55 0
def unitBits : Nat := gridHint% 55 1
def triangleBits : Nat := gridHint% 55 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((7,41),10568),((7,42),10608),((7,43),10636),((7,44),10614),((7,45),10577),((8,40),10600),((8,41),10672),((8,42),10733),((8,43),10744),((8,44),10741),((8,45),10686),((8,46),10614)]
def group1 : List Entry := [((9,40),10660),((9,41),10755),((9,42),10800),((9,43),10832),((9,44),10812),((9,45),10776),((9,46),10686),((9,47),10577),((10,39),10570),((10,40),10700),((10,41),10780),((10,42),10848)]
def group2 : List Entry := [((10,43),10864),((10,44),10865),((10,45),10812),((10,46),10741),((10,47),10614),((11,39),10566),((11,40),10682),((11,41),10787),((11,42),10840),((11,43),10879),((11,44),10864),((11,45),10832)]
def group3 : List Entry := [((11,46),10744),((11,47),10636),((12,40),10647),((12,41),10738),((12,42),10816),((12,43),10840),((12,44),10848),((12,45),10800),((12,46),10733),((12,47),10608),((13,41),10674),((13,42),10738)]
def group4 : List Entry := [((13,43),10787),((13,44),10780),((13,45),10755),((13,46),10672),((13,47),10568),((14,42),10647),((14,43),10682),((14,44),10700),((14,45),10660),((14,46),10600),((15,43),10566),((15,44),10570)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N55
