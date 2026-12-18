import Scores32
import Tiling
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

abbrev Rate := Fin 3 → ℝ
def Q : Rate := fun _=>1/4
def eps : ℝ := 1/10^11
def Local (p : Rate) := ∀ i, |p i-1/4|≤eps
def Apart (p q : Rate) (d : ℝ) := ∀ i, |p i-q i|≤d
def Sorted (p : Rate) := p 0 ≤ p 2 ∧ p 2 ≤ p 1
def cost (u : Trio) (p : Rate) := expected u (p 0) (p 1) (p 2)
def Win (u : Trio) (p : Rate) := u ∈ box 3 ∧ ∀ v ∈ box 3, cost u p ≤ cost v p

variable {u v : Trio} {p q : Rate} {d s : ℝ}
theorem winner (p : Rate) : ∃ u, Win u p := exists_winner (p 0) (p 1) (p 2)
theorem Local.prob (h : Local p) (i : Fin 3) : InUnit (p i) := by
  have r:=abs_le.mp (h i)
  unfold eps at r
  exact ⟨by linarith,by linarith⟩
theorem q_local : Local Q := by intro i;norm_num [Q,eps]
theorem Local.perm (h : Local p) (f : Fin 3 → Fin 3) : Local (p ∘ f) := fun i=>h (f i)
theorem eqQ (u : Trio) : cost u Q = energy u (1/4) := by
  have f:=expansion u (1/4)
  unfold refCost S T at f
  rw [straight_area] at f
  simp only [cost,expected,Q,bill,data]
  linarith only [f]

def avg (p a b : ℝ) := (1-p)*a+p*b
def loss (u v : Trio) (a b c : ℝ) :=
  let x:=data u
  let y:=data v
  avg a (avg b (avg c 0 (x.c-y.c)) (avg c (x.b-y.b) (x.bc-y.bc)))
    (avg b (avg c (x.a-y.a) (x.ac-y.ac)) (avg c (x.ab-y.ab) (x.abc-y.abc)))

theorem diff (u v : Trio) (p : Rate) :
    cost u p-cost v p=loss u v (p 0) (p 1) (p 2) := by
  simp only [cost,expected,bill,loss,avg]
  ring

theorem avg_move {x y z w a b m : ℝ} (ha : InUnit a) (hab : |a-b|≤s)
    (hz : |z|≤d) (hw : |w|≤d) (u : |x-z|≤m) (v : |y-w|≤m) :
    |avg a x y-avg b z w| ≤ m+2*s*d := by
  rw [show avg a x y-avg b z w=(1-a)*(x-z)+a*(y-w)+(a-b)*(w-z) by unfold avg;ring]
  refine (abs_add_le ..).trans (add_le_add (convex_abs ha u v) ?_)
  rw [abs_mul,show 2*s*d=s*(d+d) by ring]
  exact mul_le_mul hab ((abs_sub ..).trans (add_le_add hw hz)) (abs_nonneg _)
    ((abs_nonneg _).trans hab)

theorem rate_bound (h : Local p) (f : Local q) (k : Apart p q s) (c : Spread32.Close (data u) (data v) d) :
    |(cost u p-cost v p)-(cost u q-cost v q)| ≤ 6*s*d := by
  obtain ⟨a,b,g,ab,ac,bc,all⟩:=c
  have zero : |(0:ℝ)| ≤ d:=by rw [abs_zero];exact (abs_nonneg _).trans a
  have one {x y : ℝ} (i : |x|≤d) (j : |y|≤d) :
      |avg (p 2) x y-avg (q 2) x y| ≤ 0+2*s*d :=
    avg_move (h.prob 2) (k 2) i j (by simp) (by simp)
  have two {x y z w : ℝ} (i : |x|≤d) (j : |y|≤d) (l : |z|≤d) (n : |w|≤d) :
      |avg (p 1) (avg (p 2) x y) (avg (p 2) z w)-
       avg (q 1) (avg (q 2) x y) (avg (q 2) z w)| ≤ 0+2*s*d+2*s*d :=
    avg_move (h.prob 1) (k 1) (convex_abs (f.prob 2) i j) (convex_abs (f.prob 2) l n)
      (one i j) (one l n)
  rw [diff,diff,show 6*s*d=0+2*s*d+2*s*d+2*s*d by ring]
  simp only [loss]
  exact avg_move (h.prob 0) (k 0)
    (convex_abs (f.prob 1) (convex_abs (f.prob 2) zero g) (convex_abs (f.prob 2) b bc))
    (convex_abs (f.prob 1) (convex_abs (f.prob 2) a ac) (convex_abs (f.prob 2) ab all))
    (two zero g b bc) (two a ac ab all)

theorem unit_close (u v : Trio) : Spread32.Close (data u) (data v) 1 := by
  have f {x y : ℝ} (h : InUnit x) (k : InUnit y) : |x-y|≤1 := by
    rw [abs_le];unfold InUnit at *;constructor <;> linarith
  obtain ⟨a,b,c,l,m,n,t⟩:=bounded straight_area u
  obtain ⟨a',b',c',l',m',n',t'⟩:=bounded straight_area v
  exact ⟨f a a',f b b',f c c',f l l',f m m',f n n',f t t'⟩

theorem compareQ (h : Local p) (u v : Trio) :
    |(cost u p-cost v p)-(energy u (1/4)-energy v (1/4))| ≤ 6*eps := by
  simpa only [eqQ,mul_one] using rate_bound h q_local (s:=eps) h (unit_close u v)

#print axioms rate_bound
#print axioms compareQ
end Split33
end
end LimitPath
