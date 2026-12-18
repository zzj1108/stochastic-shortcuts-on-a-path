import ChambersMain
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33


def radius : ℝ := 1/10^8
def diag (r : ℝ) : Rate := fun _=>r
def Around (p : Rate) (r : ℝ) := prob16 r ∧ Apart p (diag r) radius
def Tube (p : Rate) := ∃ r, Around p r
def Feasible (p : Rate) := ∀ i, InUnit (p i)
def Almost (w : Trio) (r : ℝ) :=
  w∈box 3 ∧ ∀ v∈box 3, energy w r ≤ energy v r + 6*radius

variable {u v : Trio} {p q : Rate} {d s r : ℝ}
theorem Tube.perm (h : Tube p) (σ : Label18) : Tube (p ∘ σ) := by
  obtain ⟨r,g,e⟩:=h
  exact ⟨r,g,fun i=>e (σ i)⟩

theorem diag_prob (h : prob16 r) : Feasible (diag r) := by
  intro i
  unfold diag
  exact ⟨by linarith [h.1],by linarith [h.2]⟩
theorem Tube.prob (h : Tube p) : Feasible p := by
  obtain ⟨r,g,e⟩:=h
  intro i
  have k:=abs_le.mp (e i)
  unfold diag radius at k
  exact ⟨by linarith [g.1],by linarith [g.2]⟩
theorem eq_diag (u : Trio) (r : ℝ) : cost u (diag r) = energy u r := by
  have f:=expansion u r
  unfold refCost S T at f
  rw [straight_area] at f
  simp only [cost,expected,diag,bill,data]
  linarith only [f]

theorem compare (h : Feasible p) (f : Feasible q) (k : Apart p q s) (c : Spread32.Close (data u) (data v) d) :
    |(cost u p-cost v p)-(cost u q-cost v q)| ≤ 6*s*d := by
  obtain ⟨a,b,g,ab,ac,bc,all⟩:=c
  have zero : |(0:ℝ)| ≤ d:=by rw [abs_zero];exact (abs_nonneg _).trans a
  have one {x y : ℝ} (i : |x|≤d) (j : |y|≤d) :
      |Split33.avg (p 2) x y-Split33.avg (q 2) x y| ≤ 0+2*s*d :=
    avg_move (h 2) (k 2) i j (by simp) (by simp)
  have two {x y z w : ℝ} (i : |x|≤d) (j : |y|≤d) (l : |z|≤d) (n : |w|≤d) :
      |Split33.avg (p 1) (Split33.avg (p 2) x y) (Split33.avg (p 2) z w)-
       Split33.avg (q 1) (Split33.avg (q 2) x y) (Split33.avg (q 2) z w)| ≤ 0+2*s*d+2*s*d :=
    avg_move (h 1) (k 1) (convex_abs (f 2) i j) (convex_abs (f 2) l n)
      (one i j) (one l n)
  rw [diff,diff,show 6*s*d=0+2*s*d+2*s*d+2*s*d by ring]
  simp only [loss]
  exact avg_move (h 0) (k 0)
    (convex_abs (f 1) (convex_abs (f 2) zero g) (convex_abs (f 2) b bc))
    (convex_abs (f 1) (convex_abs (f 2) a ac) (convex_abs (f 2) ab all))
    (two zero g b bc) (two a ac ab all)


theorem almost (h : Around p r) (w : Win u p) : Almost u r := by
  refine ⟨w.1,fun v hv=>?_⟩
  have g:Tube p:=⟨r,h⟩
  have b:=(abs_le.mp (compare g.prob (diag_prob h.1) h.2 (unit_close u v))).1
  rw [eq_diag,eq_diag] at b
  linarith only [w.2 _ hv,b]
theorem Almost.flip (h : Almost u r) : Almost (flipped u) r :=
  ⟨flip_mem h.1,fun v a=>by rw [flip_energy];exact h.2 v a⟩
theorem Almost.shared (h : Almost u r) (k : prob16 r) :
    7/1000<width17 r ∧ ∀ i j, width17 r≤(u i).2-(u j).1 := by
  apply (shared17 h.1 (by linarith [k.1] : 0<r) (by linarith [k.2] : r≤2/5) ?_).1
  apply (h.2 _ last15.valid).trans
  have a : (7/10:ℝ)^2≤(1-r)^2:=by nlinarith [k.2]
  unfold expense17 radius
  linarith only [mul_le_mul k.1 a (by norm_num) (by linarith [k.1])]
#print axioms almost
#print axioms Almost.shared

end Tube34
end
end LimitPath
