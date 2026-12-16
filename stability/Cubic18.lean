import Radix18
import Tags18
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

namespace Audit18
structure Pack where
 z : ℤ
 m : ℕ
def Pack.plus (x y : Pack) : Pack := ⟨x.z+y.z,x.m+y.m⟩
def Pack.times (x y : Pack) : Pack := ⟨x.z*y.z,x.m*y.m⟩
def Pack.scale (a : ℤ) (x : Pack) : Pack := ⟨a*x.z,a.natAbs*x.m⟩
inductive Lin
 | var (i : Idx)
 | add (a b : Lin)
 | sc (a : ℤ) (b : Lin)
inductive Cub
 | tri (a b c : Lin)
 | add (a b : Cub)
 | sc (a : ℤ) (b : Cub)
def Lin.val (v : V) : Lin → ℝ
 | .var i => v i
 | .add a b => val v a + val v b
 | .sc z a => z * val v a
def Cub.val (v : V) : Cub → ℝ
 | .tri a b c => a.val v * b.val v * c.val v
 | .add a b => val v a + val v b
 | .sc z a => z * val v a
def Lin.pk : Lin → Pack
 | .var i => ⟨↑(base ^ tag i),1⟩
 | .add a b => a.pk.plus b.pk
 | .sc z a => a.pk.scale z
def Cub.pk : Cub → Pack
 | .tri a b c => (a.pk.times b.pk).times c.pk
 | .add a b => a.pk.plus b.pk
 | .sc z a => a.pk.scale z
def vars (v : V) : Family := fun n x => ∃ i, tag i=n ∧ v i=x
def mons (v : V) := join (join (vars v) (vars v)) (vars v)
variable (v : V)
theorem Lin.rep (l : Lin) : Rep (vars v) (l.val v) l.pk.z l.pk.m := by
 induction l with
 | var i =>
   have h : vars v (tag i) (v i) := ⟨i,rfl,rfl⟩
   simpa [val,pk] using Rep.atom h 1
 | add _ _ ih jh => exact ih.add jh
 | sc a _ ih => exact ih.scale a
theorem Cub.rep (p : Cub) : Rep (mons v) (p.val v) p.pk.z p.pk.m := by
 induction p with
 | tri a b c => exact ((a.rep v).times (b.rep v)).times (c.rep v)
 | add _ _ ih jh => exact ih.add jh
 | sc a _ ih => exact ih.scale a
theorem onlyMon (n x) (h : mons v n x) : n<1200 ∧ x=ev v (decode n) := by
 obtain ⟨_,_,_,_,⟨_,_,_,_,⟨i,rfl,rfl⟩,⟨j,rfl,rfl⟩,rfl,rfl⟩,⟨k,rfl,rfl⟩,rfl,rfl⟩ := h
 exact ⟨by have := small i; have := small j; have := small k; omega,(valTag v i j k).symm⟩
def test (a b : Cub) : Bool := a.pk.z == b.pk.z && decide (a.pk.m+b.pk.m < base)
theorem equal {a b : Cub} (h : test a b=true) : a.val v=b.val v := by
 simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 have e := ((a.rep v).add ((b.rep v).scale (-1))).sound 1200
   (fun n x g => (onlyMon v n x g).1)
   (fun n x y g k => (onlyMon v n x g).2.trans (onlyMon v n y k).2.symm)
   (by rw [h.1];ring) (by simpa using h.2)
 push_cast at e
 linarith
end Audit18
end
end LimitPath
