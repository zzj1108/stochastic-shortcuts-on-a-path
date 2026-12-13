import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
abbrev sample : Sample := ⟨28,(5,22),1360,3654,2718,1436,6,57⟩
def pathBits : Nat := gridHint% 28 0
def unitBits : Nat := gridHint% 28 1
def triangleBits : Nat := gridHint% 28 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((1,19),1150),((1,20),1176),((1,21),1199),((1,22),1200),((1,23),1195),((1,24),1166),((1,25),1128),((2,18),1178),((2,19),1216),((2,20),1252),((2,21),1266),((2,22),1275)]
def group1 : List Entry := [((2,23),1260),((2,24),1237),((2,25),1188),((2,26),1128),((3,17),1167),((3,18),1218),((3,19),1268),((3,20),1296),((3,21),1320),((3,22),1320),((3,23),1313),((3,24),1280)]
def group2 : List Entry := [((3,25),1237),((3,26),1166),((4,17),1180),((4,18),1245),((4,19),1288),((4,20),1328),((4,21),1344),((4,22),1354),((4,23),1338),((4,24),1313),((4,25),1260),((4,26),1195)]
def group3 : List Entry := [((5,17),1181),((5,18),1240),((5,19),1297),((5,20),1330),((5,21),1358),((5,22),1360),((5,23),1354),((5,24),1320),((5,25),1275),((5,26),1200),((6,17),1150),((6,18),1225)]
def group4 : List Entry := [((6,19),1276),((6,20),1323),((6,21),1344),((6,22),1358),((6,23),1344),((6,24),1320),((6,25),1266),((6,26),1199),((7,18),1180),((7,19),1247),((7,20),1288),((7,21),1323)]
def group5 : List Entry := [((7,22),1330),((7,23),1328),((7,24),1296),((7,25),1252),((7,26),1176),((8,18),1128),((8,19),1190),((8,20),1247),((8,21),1276),((8,22),1297),((8,23),1288),((8,24),1268)]
def group6 : List Entry := [((8,25),1216),((8,26),1150),((9,19),1128),((9,20),1180),((9,21),1225),((9,22),1240),((9,23),1245),((9,24),1218),((9,25),1178),((10,21),1150),((10,22),1181),((10,23),1180)]
def group7 : List Entry := [((10,24),1167)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N28
