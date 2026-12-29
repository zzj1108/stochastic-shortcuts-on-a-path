import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S728
def a (u : Nat) :=
  if u < 319 then 4 else
  if u < 409 then 6 else
  if u < 491 then 8 else
  if u < 565 then 10 else
  if u < 631 then 12 else
  if u < 689 then 14 else
  if u < 739 then 16 else 18
def K (u : Nat) :=
  if u < 271 then 56 else
  if u < 365 then 54 else
  if u < 451 then 52 else
  if u < 529 then 50 else
  if u < 599 then 48 else
  if u < 661 then 46 else
  if u < 715 then 44 else 42
def w (u : Nat) :=
  if u < 309 then 5 else
  if u < 319 then 6 else
  if u < 343 then 6 else
  if u < 388 then 7 else
  if u < 414 then 8 else
  if u < 455 then 9 else
  if u < 491 then 10 else
  if u < 510 then 11 else
  if u < 546 then 12 else
  if u < 565 then 13 else
  if u < 585 then 14 else
  if u < 616 then 15 else
  if u < 631 then 16 else
  if u < 639 then 17 else
  if u < 665 then 18 else
  if u < 689 then 19 else
  if u < 693 then 21 else
  if u < 713 then 22 else
  if u < 732 then 23 else
  if u < 739 then 24 else
  if u < 742 then 27 else
  if u < 754 then 28 else 29
def v (x : Nat) := 1+x*(59-x)
def req (u : Nat) := K u*(58-w u)+4*(u-58)
def ok (u : Nat) := decide (a u+4 ≤ K u ∧ K u ≤ 58 ∧
    u < v (a u+2) ∧ u < v (K u-2) ∧ w u ≤ 58 ∧
    2*u+w u*(w u+1) < 2*(w u+1)*(58-a u) ∧ 3714 ≤ req u)
theorem scan : ∀ i : Fin 500, ok (260+i.val)=true := by decide +kernel
theorem middle (u B : Nat) (l : 260 ≤ u) (r : u < 760)
    (h : ok u=true → req u ≤ 2*B) (p : B%2=0) : 1858 ≤ B := by
  have c := scan ⟨u-260,by omega⟩
  dsimp only at c
  rw [show 260+(u-260)=u by omega] at c
  have x := h c
  have y := of_decide_eq_true c
  omega
#print axioms scan
#print axioms middle
end S728
