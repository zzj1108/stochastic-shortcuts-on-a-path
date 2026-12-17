import Branches25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology


def Longer25 (u : Trio) := ∃ a x y : ℝ, y<x ∧ Orbit25 (triple a x x y) u
def val25 (p : ℝ) := (threeValue24 p-base25 p)/p^4

theorem wrong25 (hp : 0<p) : ¬Longer25 (trial25 p 1) := by
  rintro ⟨a,x,y,h0,o⟩
  have f (v : Trio) (m : Acts25 (triple a x x y) v) :
      ∃ i j k, i≠j ∧ dt (v k)<dt (v i) ∧ dt (v k)<dt (v j) := by
    obtain ⟨i,j,k,o0,c0,c1,c2⟩:=m
    refine ⟨i,j,k,o0.1,?_⟩
    rw [← c0,← c1,← c2,triple0,triple1,triple2]
    simp only [dt]
    constructor <;> linarith
  let v:=trial25 p 1
  have j0 : ∃ i j k, i≠j ∧ dt (v k)<dt (v i) ∧ dt (v k)<dt (v j) := by
    rcases o with m|m
    · exact f _ m
    · have g (i : Fin 3) : dt (flipped v i)=dt (v i) := by
        simp only [dt,flipped,flipEdge];ring
      simpa only [g] using f (flipped v) m
  have g (i k : Fin 3) (h1 : dt (v k)<dt (v i)) : i=2 := by
    have t0:=mul_pos hp param.2.2.2.2.1
    have l : i=0 ∨ i=1 ∨ i=2:=by omega
    have b : k=0 ∨ k=1 ∨ k=2:=by omega
    rcases l with rfl|rfl|rfl
    · rcases b with rfl|rfl|rfl <;>
        simp only [v,trial25,layout25,triple0,triple1,triple2,dt] at h1 <;> linarith
    · rcases b with rfl|rfl|rfl <;>
        simp only [v,trial25,layout25,triple0,triple1,triple2,dt] at h1 <;> linarith
    · rfl
  obtain ⟨i,j,k,o0,h1,h2⟩:=j0
  exact o0 ((g i k h1).trans (g j k h2).symm)

theorem rigidity25 (he : 0<r) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ u∈Cap24 0, long25-r<norm25 u p ∧
      (norm25 u p≤short25-r → Longer25 u) := by
  filter_upwards [lower_branch25 he (t:=1) (Or.inl rfl),
    lower_branch25 he (t:=-1) (Or.inr rfl), self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/1000 by norm_num))] with p f g h1 h2
  have hp : SmallP p:=⟨h1,le_of_lt h2⟩
  intro u hu
  by_cases l : norm25 u p≤10
  · obtain ⟨a,x,y,m,k0⟩:=normal25 hp hu (base_bound25 hp l)
    have e : norm25 (layout25 p a x y) p=norm25 u p:=by rw [norm25,same25 m];rfl
    rcases le_or_gt x y with j|j
    · have b0:=f a x y k0.1 (by rw [abs_of_nonpos (sub_nonpos.mpr j)];ring)
      rw [choice25.1,e] at b0
      exact ⟨by linarith only [b0,signs25],fun z=>False.elim (by linarith only [b0,z])⟩
    · have b0:=g a x y k0.1 (by rw [abs_of_nonneg (sub_nonneg.mpr j.le)];ring)
      rw [choice25.2.1,e] at b0
      exact ⟨b0,fun _=>⟨_,_,_,add_lt_add_left (mul_lt_mul_of_pos_left j hp.1) B,m⟩⟩
  · exact ⟨by linarith only [l,he,choice25,signs25],
       fun z=>False.elim (by linarith only [l,he,z,choice25])⟩

theorem norm_eq25 (h0 : BestCap24 u p 0) : val25 p=norm25 u p := by
  rw [val25,three_val24,cap_val24 h0];rfl

theorem quartic25 :
    Tendsto val25 (𝓝[>] 0) (𝓝 long25) := by
  rw [Metric.tendsto_nhds]
  intro ε h0
  filter_upwards [rigidity25 h0,trials25 h0 (t:=-1) (Or.inr rfl),self_mem_nhdsWithin]
    with p f g hp
  obtain ⟨u,k0⟩:=cap_exists24 p le_rfl
  have e : norm25 u p≤norm25 (trial25 p (-1)) p:=
    div_le_div_of_nonneg_right (sub_le_sub (k0.2 _ g.1) (le_refl _)) (by positivity)
  have h1:=g.2
  rw [choice25.2.1] at h1
  rw [Real.dist_eq,norm_eq25 k0,abs_lt]
  constructor <;> linarith only [(f u k0.1).1,e,abs_lt.mp h1]

#print axioms wrong25
#print axioms rigidity25
#print axioms quartic25
end
end LimitPath
