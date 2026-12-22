import Transfer
set_option autoImplicit false
namespace Transport
variable {P L D : Type} {p : Universe P} {l : Universe L}
variable {B : P → L → Int} {C : D → L → Int} {R : D → P → Int}

def Integral (p : Universe P) (R : D → P → Int) (v : P → Int) :=
  ∃ w : D → Int, ∀ i, S p.ls (fun x => H R i x * v x) = 56 * w i

theorem integral_iff (v : P → Int) (z : S p.ls v = 0) :
    Integral p R v ↔ ∀ i, 7 ∣ S p.ls (fun x => R i x * v x) := by
  constructor
  · rintro ⟨w,h⟩ i
    have e := h i
    rw [reduce v z] at e
    exact ⟨w i,by omega⟩
  · intro h
    refine ⟨fun i => Classical.choose (h i), fun i => ?_⟩
    rw [reduce v z]
    have e := Classical.choose_spec (h i)
    change 8 * S p.ls (fun x => R i x * v x) = 56 * Classical.choose (h i)
    omega

theorem multiples (v : P → Int) (z : S p.ls v = 0) :
    Integral p R (fun x => 7 * v x) := by
  apply (integral_iff _ (by rw [scale,z,Int.mul_zero])).2
  intro i
  refine ⟨S p.ls (fun x => R i x * v x),?_⟩
  simp only [Int.mul_left_comm (R i _) 7,scale]

theorem forward (u : Inc p l B C R) (y : L → Int) (hy : S l.ls y = 0) :
    let v := fun x => S l.ls (fun k => B x k * y k)
    let w := fun i => S l.ls (fun k => C i k * y k)
    S p.ls v = 0 ∧ (∀ i, S p.ls (fun x => H R i x * v x) = 56 * w i) ∧
    ∀ i, 7 ∣ S p.ls (fun x => R i x * v x) := by
  intro v w
  have z : S p.ls v = 0 := by
    unfold v
    rw [swap]
    simp only [right,u.lines,scale,hy,Int.mul_zero]
  have f (i : D) : S p.ls (fun x => H R i x * v x) = 56 * w i := by
    unfold v w
    simp only [←scale]
    rw [swap]
    simp only [←Int.mul_assoc,right,identity u]
  exact ⟨z,f,(integral_iff v z).1 ⟨w,f⟩⟩

theorem difference (u : Inc p l B C R) (a b : L) :
    Integral p R (fun x => B x a - B x b) := by
  refine ⟨fun i => C i a - C i b, fun i => ?_⟩
  simp only [Int.mul_sub,sub,identity u]

theorem excluded {v : P → Int} (z : S p.ls v = 0) (i : D)
    (one : S p.ls (fun x => R i x * v x) = 1) : ¬Integral p R v := by
  intro h
  have bad := (integral_iff v z).1 h i
  rw [one] at bad
  omega

#print axioms integral_iff
#print axioms multiples
#print axioms forward
#print axioms difference
#print axioms excluded
end Transport
