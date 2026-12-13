import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
abbrev sample : Sample := ⟨52,(10,41),9160,23426,18315,9430,10,235⟩
def pathBits : Nat := gridHint% 52 0
def unitBits : Nat := gridHint% 52 1
def triangleBits : Nat := gridHint% 52 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((5,38),8608),((5,39),8678),((5,40),8704),((5,41),8719),((5,42),8688),((5,43),8643),((6,36),8575),((6,37),8680),((6,38),8778),((6,39),8832),((6,40),8876),((6,41),8874)]
def group1 : List Entry := [((6,42),8859),((6,43),8796),((6,44),8717),((6,45),8588),((7,36),8680),((7,37),8807),((7,38),8890),((7,39),8964),((7,40),8992),((7,41),9008),((7,42),8976),((7,43),8929)]
def group2 : List Entry := [((7,44),8832),((7,45),8717),((8,35),8606),((8,36),8763),((8,37),8876),((8,38),8981),((8,39),9040),((8,40),9088),((8,41),9088),((8,42),9074),((8,43),9010),((8,44),8929)]
def group3 : List Entry := [((8,45),8796),((8,46),8643),((9,35),8644),((9,36),8788),((9,37),8925),((9,38),9016),((9,39),9097),((9,40),9130),((9,41),9150),((9,42),9120),((9,43),9074),((9,44),8976)]
def group4 : List Entry := [((9,45),8859),((9,46),8688),((10,35),8624),((10,36),8794),((10,37),8918),((10,38),9033),((10,39),9100),((10,40),9155),((10,41),9160),((10,42),9150),((10,43),9088),((10,44),9008)]
def group5 : List Entry := [((10,45),8874),((10,46),8719),((11,35),8586),((11,36),8744),((11,37),8894),((11,38),8996),((11,39),9087),((11,40),9128),((11,41),9155),((11,42),9130),((11,43),9088),((11,44),8992)]
def group6 : List Entry := [((11,45),8876),((11,46),8704),((12,36),8678),((12,37),8816),((12,38),8944),((12,39),9022),((12,40),9087),((12,41),9100),((12,42),9097),((12,43),9040),((12,44),8964),((12,45),8832)]
def group7 : List Entry := [((12,46),8678),((13,37),8724),((13,38),8840),((13,39),8944),((13,40),8996),((13,41),9033),((13,42),9016),((13,43),8981),((13,44),8890),((13,45),8778),((13,46),8608),((14,37),8580)]
def group8 : List Entry := [((14,38),8724),((14,39),8816),((14,40),8894),((14,41),8918),((14,42),8925),((14,43),8876),((14,44),8807),((14,45),8680),((15,39),8678),((15,40),8744),((15,41),8794),((15,42),8788)]
def group9 : List Entry := [((15,43),8763),((15,44),8680),((15,45),8575),((16,40),8586),((16,41),8624),((16,42),8644),((16,43),8606)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N52
