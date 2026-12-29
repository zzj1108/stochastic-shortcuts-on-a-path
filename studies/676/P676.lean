import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S676
def row (g t k : Nat) : Bool := decide (∀ i : Fin k,
  let l := i.val
  (2*l < g ∨ t < l*(g-l)) ∧
  ∀ j : Fin k, let d := j.val+1
    l < d ∨ 2*t < d*((3*g+1)/2-d+l) ∨ 2*t < (g-d)*(g-l)+l)
theorem floorShort (g t k L : Nat) (h : row g t k = true)
    (a : g ≤ 2*L) (b : L*(g-L) ≤ t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨L,u⟩).1
  change 2*L < g ∨ t < L*(g-L) at w
  omega
theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
    (a : 0 < d) (b : d ≤ l) (c : l ≤ L)
    (e : d*((3*g+1)/2-d+l) ≤ 2*t)
    (f : (g-d)*(g-l)+l ≤ 2*t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨l,by omega⟩).2 ⟨d-1,by omega⟩
  change l < d-1+1 ∨ 2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l) ∨
    2*t < (g-(d-1+1))*(g-l)+l at w
  rw [Nat.sub_add_cancel a] at w
  omega
theorem step0 : row 58 720 26 = true := by decide +kernel
theorem step1 : row 57 694 26 = true := by decide +kernel
theorem step2 : row 56 668 25 = true := by decide +kernel
theorem step3 : row 55 643 25 = true := by decide +kernel
theorem step4 : row 54 618 25 = true := by decide +kernel
theorem step5 : row 53 593 24 = true := by decide +kernel
theorem step6 : row 52 569 25 = true := by decide +kernel
theorem step7 : row 51 544 24 = true := by decide +kernel
theorem step8 : row 50 520 24 = true := by decide +kernel
theorem step9 : row 49 496 24 = true := by decide +kernel
theorem step10 : row 48 472 24 = true := by decide +kernel
theorem step11 : row 47 448 24 = true := by decide +kernel
theorem step12 : row 46 424 24 = true := by decide +kernel
theorem step13 : row 45 400 24 = true := by decide +kernel
theorem step14 : row 44 376 24 = true := by decide +kernel
theorem step15 : row 43 352 24 = true := by decide +kernel
theorem step16 : row 42 328 24 = true := by decide +kernel
theorem step17 : row 41 304 24 = true := by decide +kernel
theorem step18 : row 40 280 24 = true := by decide +kernel
theorem step19 : row 39 256 25 = true := by decide +kernel
theorem budget (t u a : Nat) (h : t ≤ 720) (s : 464 ≤ a)
    (r : u+a = t) : u ≤ 256 := by omega
theorem losses : (26+26+25+25+25+24+25+24+24+24+24+24+24+24+24+24+24+24+24:Nat)=464 := by decide
#print axioms floorShort
#print axioms floorLong
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms step7
#print axioms step8
#print axioms step9
#print axioms step10
#print axioms step11
#print axioms step12
#print axioms step13
#print axioms step14
#print axioms step15
#print axioms step16
#print axioms step17
#print axioms step18
#print axioms step19
#print axioms budget
#print axioms losses
end S676
