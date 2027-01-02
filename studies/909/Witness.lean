import Sums
namespace Witness909
open Star908 Capacity909

def tags : List Nat := [3,4,5,6,7]
def fee (a b : Nat) := if a=b then 1 else 0
def sides (a c d : Nat) :=
  fee a 4 + fee a 6 + fee c 5 + fee c 7 + 2*fee c 3 + fee d 5

def valid (a b c d : Nat) :=
  (a ^^^ b ^^^ c ^^^ d)=3 → fee a 3 + fee d 7 ≤ sides a c d
instance (a b c d : Nat) : Decidable (valid a b c d) := by unfold valid; infer_instance

theorem box : ∀ a ∈ tags, ∀ b ∈ [3,4,6], ∀ c ∈ [3,5,6,7], ∀ d ∈ tags,
    valid a b c d := by decide +kernel

structure Client where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  sa : a∈tags
  sb : b∈[3,4,6]
  sc : c∈[3,5,6,7]
  sd : d∈tags
  parity : a ^^^ b ^^^ c ^^^ d = 3

def vol (l : List Client) (r : Client → Nat) (v : Nat) :=
  total l (fun x => fee (r x) v)

theorem inequality (l : List Client) :
    vol l Client.a 3 + vol l Client.d 7 ≤
    vol l Client.a 4 + vol l Client.a 6 + vol l Client.c 5 + vol l Client.c 7 +
    2*vol l Client.c 3 + vol l Client.d 5 := by
  have r := sumLe l (fun x => fee x.a 3 + fee x.d 7) (fun x => sides x.a x.c x.d)
      (fun x _ => box x.a x.sa x.b x.sb x.c x.sc x.d x.sd x.parity)
  unfold sides at r
  rw [plus,plus,plus,plus,plus,plus,scale] at r
  exact r

theorem reject (l : List Client)
    (a : vol l Client.a 3=22 ∧ vol l Client.a 4=5 ∧ vol l Client.a 6=5)
    (c : vol l Client.c 3=8 ∧ vol l Client.c 5=6 ∧ vol l Client.c 7=10)
    (d : vol l Client.d 5=5 ∧ vol l Client.d 7=29) : False := by
  have := inequality l
  omega
end Witness909

#print axioms Witness909.box
#print axioms Witness909.inequality
#print axioms Witness909.reject
