import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
abbrev sample : Sample := ⟨32,(6,25),2058,5456,4113,2154,6,84⟩
def pathBits : Nat := gridHint% 32 0
def unitBits : Nat := gridHint% 32 1
def triangleBits : Nat := gridHint% 32 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((2,22),1827),((2,23),1860),((2,24),1889),((2,25),1892),((2,26),1888),((2,27),1856),((3,21),1848),((3,22),1896),((3,23),1941),((3,24),1960),((3,25),1973),((3,26),1958)]
def group1 : List Entry := [((3,27),1934),((3,28),1880),((4,20),1824),((4,21),1888),((4,22),1950),((4,23),1986),((4,24),2017),((4,25),2020),((4,26),2015),((4,27),1980),((4,28),1934),((4,29),1856)]
def group2 : List Entry := [((5,20),1834),((5,21),1914),((5,22),1968),((5,23),2018),((5,24),2040),((5,25),2055),((5,26),2040),((5,27),2015),((5,28),1958),((5,29),1888),((6,20),1831),((6,21),1904)]
def group3 : List Entry := [((6,22),1974),((6,23),2016),((6,24),2052),((6,25),2058),((6,26),2055),((6,27),2020),((6,28),1973),((6,29),1892),((7,21),1883),((7,22),1946),((7,23),2004),((7,24),2032)]
def group4 : List Entry := [((7,25),2052),((7,26),2040),((7,27),2017),((7,28),1960),((7,29),1889),((8,21),1828),((8,22),1909),((8,23),1960),((8,24),2004),((8,25),2016),((8,26),2018),((8,27),1986)]
def group5 : List Entry := [((8,28),1941),((8,29),1860),((9,22),1840),((9,23),1909),((9,24),1946),((9,25),1974),((9,26),1968),((9,27),1950),((9,28),1896),((9,29),1827),((10,23),1828),((10,24),1883)]
def group6 : List Entry := [((10,25),1904),((10,26),1914),((10,27),1888),((10,28),1848),((11,25),1831),((11,26),1834),((11,27),1824)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N32
