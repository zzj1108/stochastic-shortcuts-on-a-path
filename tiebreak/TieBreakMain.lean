import Selection25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology


def margin25 := short25-long25
def guarantee25 (p b : ℝ) :=
  ∀ u∈Cap24 0, energy u p≤threeValue24 p+b*p^4 → Longer25 u

theorem tolerance25 (hp : 0<p) (u : Trio) (b : ℝ) :
    energy u p≤threeValue24 p+b*p^4 ↔ norm25 u p≤val25 p+b := by
  unfold val25 norm25
  rw [div_le_iff₀ (pow_pos hp 4),add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 hp.ne')]
  constructor <;> intro k0 <;> linarith

theorem select25 (l : b<margin25) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, guarantee25 p b := by
  have d:=sub_pos.mpr l
  let ε:=(margin25-b)/3
  have e : 0<ε:=by unfold ε;positivity
  filter_upwards [rigidity25 e,Metric.tendsto_nhds.mp quartic25 ε e,self_mem_nhdsWithin]
    with p k0 k1 hp
  intro u g h0
  rw [Real.dist_eq] at k1
  apply (k0 u g).2
  have f:=(tolerance25 hp u b).mp h0
  unfold ε margin25 at *
  linarith only [f,l,abs_lt.mp k1]

theorem reverse25 (l : margin25<b) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ¬guarantee25 p b := by
  have d:=sub_pos.mpr l
  let ε:=(b-margin25)/3
  have e : 0<ε:=by unfold ε;positivity
  filter_upwards [trials25 e (t:=1) (Or.inl rfl),Metric.tendsto_nhds.mp quartic25 ε e,
    self_mem_nhdsWithin] with p k0 k1 hp
  intro f
  apply wrong25 hp
  apply f _ k0.1
  rw [tolerance25 hp]
  have g:=k0.2
  rw [choice25.1] at g
  rw [Real.dist_eq] at k1
  unfold ε margin25 at *
  linarith only [l,abs_lt.mp k1,abs_lt.mp g]

theorem optimal25 :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ u, BestCap24 u p 0 → Longer25 u := by
  filter_upwards [select25 (b:=0) (sub_pos.mpr signs25.2)] with p k0
  intro u h0
  apply k0 u h0.1
  rw [three_val24,cap_val24 h0,zero_mul,add_zero]

theorem constants25 : long25=(15+23*Real.sqrt 2)/28*V^2 ∧
    short25=(111-23*Real.sqrt 2)/28*V^2 ∧ margin25=(48-23*Real.sqrt 2)/14*V^2 := by
  unfold margin25 long25 short25 τ
  constructor
  · ring
  constructor <;> ring

#print axioms constants25
#print axioms select25
#print axioms reverse25
#print axioms optimal25
end
end LimitPath
