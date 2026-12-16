import Uniqueness
import QuadraticLimit
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {p a x y z : ℝ} {u : Trio}

theorem Represents.energy_eq (r : Represents u a x y z) (p : ℝ) :
    energy (triple a x y z) p=energy u p := by
  have g {v : Trio} {i j k : Fin 3} (h : Order3 i j k)
      (m : Matching (triple a x y z) v i j k) : energy (triple a x y z) p=energy v p := by
    obtain ⟨s,t,w⟩:=matched h m
    have e:=expansion (triple a x y z) p
    rw [s,t,w,← expansion v p] at e
    linarith only [e]
  obtain ⟨i,j,k,h,m|m⟩:=r
  · exact g h m
  · exact (g h m).trans (flip_energy u p)

theorem classify (hp : Tiny p) : ∃ a x y z, Canonical p a x y z ∧
    (∀ u : Trio, u∈box 3 → (Best u p ↔ Represents u a x y z)) ∧
    (∀ b l m n, sector b l m n → Critical p b l m n → a=b ∧ x=l ∧ y=m ∧ z=n) := by
  obtain ⟨w,o⟩:=best_exists 3 p
  obtain ⟨a,x,y,z,_,c⟩:=normalize_triple hp o
  refine ⟨a,x,y,z,c,?_,fun _ _ _ _ s t=>unique_critical hp.small (in_sector hp c) s
    (stationary hp.1 c.inside c.best) t⟩
  intro u h
  constructor
  · intro e
    obtain ⟨b,l,m,n,r,k⟩:=normalize_triple hp e
    obtain ⟨rfl,rfl,rfl,rfl⟩:=canonical_unique hp c k
    exact r
  · intro r
    exact ⟨h,fun v hv=>by rw [← r.energy_eq];exact c.best.2 v hv⟩

theorem imbalance_value : cx+cz-2*cy<0 := by
  have t : 7/5 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  unfold cx cy cz
  linarith only [t,Real.sqrt_nonneg 2]

theorem gap_limit {p a x y z : ℕ→ℝ} (h : ∀ i, Tiny (p i)) (l : Tendsto p atTop (𝓝 0))
    (o : ∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) :
    Tendsto (fun i=>((z i-y i)-(y i-x i))/(p i)^2) atTop (𝓝 (cx+cz-2*cy)) ∧
      ∀ᶠ i in atTop, z i-y i < y i-x i := by
  have t:=second_limits h l o
  have g : Continuous (fun v : Output4 => v.2.1+v.2.2.2-2*v.2.2.1) := by fun_prop
  have r : Tendsto (fun i=>((z i-y i)-(y i-x i))/(p i)^2) atTop (𝓝 (cx+cz-2*cy)) := by
    apply (g.continuousAt.tendsto.comp t).congr'
    exact Eventually.of_forall fun i=>by simp only [Function.comp_apply,output4];ring
  refine ⟨r,?_⟩
  filter_upwards [r.eventually_lt_const imbalance_value] with i hi
  have j:0<(p i)^2:=pow_pos (h i).1 _
  exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ j).mp hi)
#print axioms classify
#print axioms gap_limit
end
end LimitPath
