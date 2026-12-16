import Crossing
import Transfer
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Ladder
noncomputable section

def band (n a y : ℤ) :=
  -n ≤ 2000000*(8*y-a*n) ∧ 2000000*(8*y-a*n) ≤ n
def corridor (n : ℤ) (v : Layout) :=
  band n 1 v.f.1 ∧ band n 5 v.f.2 ∧ band n 1 v.g.1 ∧
  band n 7 v.g.2 ∧ band n 3 v.h.1 ∧ band n 7 v.h.2

theorem exclude_corridor {n : ℤ} {v : Layout} (h : 4000000000≤n) (c : corridor n v)
    {p : ℝ} (u : 0<p) (l : p<1) : ¬optimal n v p := by
  let t := (n-2)/320
  let e := t/20000
  have q : 12500000-1≤t := by unfold t;omega
  have s : 320*t+2≤n := by unfold t;omega
  have r : n≤320*t+321 := by unfold t;omega
  have b : 20000*e≤t := by unfold e;omega
  have m : t<20000*e+20000 := by unfold e;omega
  have z : close e (center t) v := by
    obtain ⟨a,f,g,i,j,k⟩ := c
    unfold band at a f g i j k
    simp only [close,center,matched,near]
    repeat' first | constructor | omega
  exact tube (by omega) s (by omega) (by omega) (by omega) z u l

theorem arbitrarily_large (N : ℕ) : ∃ t : ℤ, N≤8*t+2 ∧ 21≤t ∧
    legal (8*t+2) (base t) ∧ legal (8*t+2) (slide t) ∧
    (∃ p q r : ℝ, 0<p ∧ p<q ∧ q<r ∧ r<1 ∧
      expected (8*t+2) (base t) p<expected (8*t+2) (slide t) p ∧
      expected (8*t+2) (slide t) q<expected (8*t+2) (base t) q ∧
      expected (8*t+2) (base t) r<expected (8*t+2) (slide t) r) ∧
    ∀ p : ℝ, 0<p → p<1 → ¬optimal (8*t+2) (base t) p ∧ ¬optimal (8*t+2) (slide t) p := by
  let t : ℤ := N+21
  have k : 21≤t := by unfold t;omega
  have m : 2≤t := by omega
  obtain ⟨a,b,c,d,f⟩ := pairwise m
  refine ⟨t,by unfold t;omega,k,legal_base m,legal_slide m,?_,?_⟩
  · exact ⟨1/2,3/4,4*(t:ℝ)/(1+4*t),by norm_num,by norm_num,a,b,c,d,f⟩
  · exact fun _ h u=>⟨base_never (by omega) h u,slide_never k h u⟩

#print axioms exclude_corridor
#print axioms arbitrarily_large
end
end Ladder
