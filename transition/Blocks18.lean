import Cubic18
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

namespace Audit18
open Lin Cub
def df (x y : Lin) := Lin.add x (.sc (-1) y)
def p1 := Lin.var 0
def p2 := Lin.add p1 (.var 1)
def p3 := Lin.add p2 (.var 2)
def p4 := Lin.add p3 (.var 3)
def p5 := Lin.add p4 (.var 4)
def p6 := Lin.add p5 (.var 5)
def p7 := Lin.add p6 (.var 6)
def tail (x : Lin) := tri x x (.add (.sc 12 p7) (.sc (-8) x))
def mid (x : Lin) := tri x x (.add (.sc 6 p7) (.sc (-3) x))
def oneC (a b : Lin) := Cub.add (tail a) (.add (mid (df b a)) (tail (df p7 b)))
def coreC (l r x y z : Lin) :=
 Cub.add (tail l) (.add (tail r) (.add (mid x) (.add (mid y) (mid z))))
def crossC (l r x y z s : Lin) :=
 let w := Lin.add x (.add y z)
 let u := Lin.add x z
 Cub.add (coreC l r x y z) (.sc 3
  (.add (.sc 8 (tri s l r))
  (.add (tri s (.add l r) (.add (.sc 4 w) (.sc (-6) s)))
  (.add (.sc 5 (tri s s s)) (.add (.sc (-5) (tri s s w))
  (.add (tri s u u) (.add (tri s y y)
  (.add (.sc 2 (tri s x z)) (.sc 4 (tri s y u))))))))))
def nestC (l r x y z s : Lin) :=
 let u := Lin.add x z
 Cub.add (coreC l r x y z) (.sc 3
  (.add (.sc 4 (tri s (.add l r) (df (.add u (.sc 2 y)) s)))
  (.add (tri s s (.add (.sc 2 s) (.add (.sc (-3) u) (.sc (-4) y))))
  (.add (tri s u u) (.add (.sc 2 (tri s x z)) (.sc 4 (tri s y u)))))))
def fuseC := Cub.add (coreC p1 (df p7 p6) (.var 1) (.var 2) (.var 3))
  (.add (mid (.var 4)) (mid (.var 5)))
def distC (x : Lin) (n : ℤ) :=
 let u := df (.sc 1000000 x) (.sc n p7)
 tri u u p7
def penalty := Cub.add (distC p1 174771) (.add (distC p2 174771)
 (.add (distC p3 281289) (.add (distC p4 681191) (.add (distC p5 832689) (distC p6 832689)))))
def goalC (s t : Cub) (k : ℤ) :=
 let unitC := tri p7 p7 p7
 let f := Cub.add (.sc 9 s) (.add (.sc 3 t) (.add fuseC (.sc (-84) unitC)))
 Cub.sc 500000000000000000 (.add (.sc 2000000000000 f) (.add (.sc k unitC) (.sc (-1) penalty)))
inductive ProofSum
 | sos (i w : ℕ) (u : Lin)
 | mon (i j k w : ℕ)
 | add (x y : ProofSum)
def select (a : List Lin) (i : ℕ) := a[i]?.getD (.var 0)
def ProofSum.out (a : List Lin) : ProofSum → Cub
 | .sos i w u => .sc w (.tri (select a i) u u)
 | .mon i j k w => .sc w (.tri (select a i) (select a j) (select a k))
 | .add x y => .add (out a x) (out a y)
variable {v : V} {a : List Lin}
theorem ProofSum.pos (p : ProofSum) (h0 : 0≤v 0) (h : ∀ l∈a, 0≤Lin.val v l) :
    0 ≤ (p.out a).val v := by
 have g (i : ℕ) : 0 ≤ (select a i).val v := by
   unfold select
   cases e : a[i]? with
   | none => exact h0
   | some b => exact h b (List.mem_of_getElem? e)
 induction p with
 | add _ _ ih jh => exact add_nonneg ih jh
 | mon i j k w =>
   simp only [out,Cub.val,Int.cast_natCast]
   exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (g i) (g j)) (g k))
 | sos i w u =>
   simp only [out,Cub.val,Int.cast_natCast,mul_assoc]
   exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (g i) (mul_self_nonneg _))
theorem check {s t : Cub} {k : ℤ} {p : ProofSum} {e : Cub}
 (eqn : test (goalC s t k) (.add (p.out a) e) = true)
 (h0 : 0≤v 0) (h : ∀ l∈a, 0≤Lin.val v l) (he : e.val v=0) :
 0 ≤ (goalC s t k).val v := by
 rw [equal v eqn, Cub.val,he,add_zero]
 exact p.pos h0 h
end Audit18
end
end LimitPath
