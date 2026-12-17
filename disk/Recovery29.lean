import GapOrder29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {u : Trio} {p r : ℝ}

def spacing29 (p : ℝ) := high29 p-mid29 p

theorem gap_exact29 (hp : Range29 p) (v : Represents u (hub29 p) (low29 p) (mid29 p) (high29 p)) :
    Four23 u r ↔ r<spacing29 p := by
  obtain ⟨_,l,m,n,_⟩:=interior29 hp
  obtain ⟨a,b,c⟩:=all_gaps29 hp
  unfold spacing29
  constructor
  · intro g
    by_contra! h
    have s : ¬Four23 (layout29 p) r := by
      have d : 0≤r := by linarith
      apply slabs24 l.le m.le
      rintro _ ⟨i,rfl|rfl⟩
      · exact Or.inl ⟨le_rfl,le_add_of_nonneg_right d⟩
      · have f : i=0 ∨ i=1 ∨ i=2:=by omega
        rcases f with rfl|rfl|rfl <;> simp only [layout29,triple0,triple1,triple2,Slab23] <;>
          first | (right;left;constructor <;> linarith) | (right;right;constructor <;> linarith)
    apply s
    obtain ⟨i,j,k,d,t|t⟩:=v
    · exact match_four28 d t g
    · exact match_four28 d t (turn_four28 g)
  · intro w
    exact lift26 v (by linarith) (by linarith) (by linarith)

theorem orbit_gap29 (hp : Range29 p) (n : ℕ) :
    |approxGap28 n p-spacing29 p| ≤ 8*p^2*(31/4*p)^n := by
  have e : spacing29 p=gapAt28 p (realBranch29 p) := by
    unfold spacing29 high29 mid29 site29 position28 gapAt28
    dsimp only
    ring
  rw [e]
  apply (gap_error28 p (iterate28 n p) (realBranch29 p)).trans
  apply (mul_le_mul_of_nonneg_left (real_error29 hp.1.le hp.2 n) (by positivity)).trans
  exact le_of_eq (by ring)

theorem orbit_sites29 (hp : Range29 p) (n : ℕ) :
    ‖position28 p (iterate28 n p) - site29 p‖ ≤ 4*p^2*(31/4*p)^n := by
  have h (u w : Output4) : position28 p u-position28 p w = p^2 • (u-w) := by
    rcases u with ⟨a,b,c,d⟩;rcases w with ⟨i,j,k,l⟩
    simp only [position28,Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [site29,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (real_error29 hp.1.le hp.2 n) (sq_nonneg p)).trans
  exact le_of_eq (by ring)

#print axioms gap_exact29
#print axioms orbit_gap29
#print axioms orbit_sites29
end
end LimitPath
