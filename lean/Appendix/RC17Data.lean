import CachedProfile
import CertificateHints
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
abbrev sample : Sample := ⟨17,(3,13),286,816,566,310,9,22⟩
def pathBits : Nat := gridHint% 17 0
def unitBits : Nat := gridHint% 17 1
def triangleBits : Nat := gridHint% 17 2
theorem path_ok : pathBits=grid sample.n path := by decide +kernel
theorem units_ok : unitBits=grid sample.n (fun _ _=>1) := by decide +kernel
theorem triangle_ok : triangleBits=grid sample.n (fun x y=>if x<y then base-1 else 0) := by decide +kernel
def group0 : List Entry := [((0,5),74),((0,6),104),((0,7),128),((0,8),158),((0,9),180),((0,10),205),((0,11),220),((0,12),235),((0,13),238),((0,14),238),((0,15),224),((0,16),204)]
def group1 : List Entry := [((1,5),86),((1,6),114),((1,7),149),((1,8),176),((1,9),207),((1,10),228),((1,11),250),((1,12),260),((1,13),268),((1,14),262),((1,15),251),((1,16),224)]
def group2 : List Entry := [((2,6),113),((2,7),146),((2,8),184),((2,9),212),((2,10),242),((2,11),260),((2,12),277),((2,13),280),((2,14),279),((2,15),262),((2,16),238),((3,6),88)]
def group3 : List Entry := [((3,7),134),((3,8),170),((3,9),209),((3,10),236),((3,11),263),((3,12),276),((3,13),286),((3,14),280),((3,15),268),((3,16),238),((4,7),100),((4,8),149)]
def group4 : List Entry := [((4,9),186),((4,10),224),((4,11),248),((4,12),270),((4,13),276),((4,14),277),((4,15),260),((4,16),235),((5,8),108),((5,9),158),((5,10),194),((5,11),229)]
def group5 : List Entry := [((5,12),248),((5,13),263),((5,14),260),((5,15),250),((5,16),220),((6,9),112),((6,10),161),((6,11),194),((6,12),224),((6,13),236),((6,14),242),((6,15),228)]
def group6 : List Entry := [((6,16),205),((7,10),112),((7,11),158),((7,12),186),((7,13),209),((7,14),212),((7,15),207),((7,16),180),((8,11),108),((8,12),149),((8,13),170),((8,14),184)]
def group7 : List Entry := [((8,15),176),((8,16),158),((9,12),100),((9,13),134),((9,14),146),((9,15),149),((9,16),128),((10,13),88),((10,14),113),((10,15),114),((10,16),104),((11,15),86)]
def group8 : List Entry := [((11,16),74)]
def entries : List Entry := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8
theorem listing : sample.active=entries := by decide +kernel
theorem inside : ∀ f∈entries,f.1.1<sample.n ∧ f.1.2<sample.n := by
  have ok : entries.all (fun f=>decide (f.1.1<sample.n ∧ f.1.2<sample.n))=true := by decide +kernel
  exact fun f h=>of_decide_eq_true (List.all_eq_true.mp ok f h)
end Shortcuts.Appendix.N17
