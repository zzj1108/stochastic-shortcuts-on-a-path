import Competitor30
import GapOrder30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p r ε : ℝ} {u : Trio}

def aligned30 (p : ℝ) (u : Trio) :=
  Represents u (hub30 p) (low30 p) (mid30 p) (high30 p)

theorem energy30 (hp : Range30 p) : energy (layout30 p) p=area base+p*value30 p :=
  closed_form (interior30 hp) p

theorem hub_mem30 (hp : Range30 p) : layout30 p ∈ hubSet := outer_hub (order30 hp)

theorem hub_dichotomy30 (hp : Range30 p) (o : u∈hubSet) :
    energy (layout30 p) p + p/100 < energy u p ∨
    ∃ b l m n, Ordered4 b l m n ∧ Represents u b l m n ∧
      energy (layout30 p) p + p*loss30 p b l m n ≤ energy u p := by
  obtain ⟨t,b,l,m,n,s,v,g⟩:=hub_cases o.1 o.2
  cases t
  · right
    refine ⟨b,l,m,n,s,v rfl,?_⟩
    rw [energy30 hp,g p,outer_eq29]
    linarith only [mul_le_mul_of_nonneg_left (outer_growth30 hp s) hp.1.le]
  · left
    rw [energy30 hp,g p]
    linarith only [mul_lt_mul_of_pos_left (inner_loss30 hp s) hp.1]

theorem hub_near30 (hp : Range30 p) (o : u∈hubSet)
    (h : energy u p ≤ energy (layout30 p) p + ε) (e : ε ≤ p/100) :
    ∃ b l m n, Ordered4 b l m n ∧ Represents u b l m n ∧ loss30 p b l m n ≤ ε/p := by
  rcases hub_dichotomy30 hp o with s|⟨b,l,m,n,i,g,d⟩
  · linarith
  · refine ⟨b,l,m,n,i,g,(le_div_iff₀ hp.1).mpr ?_⟩
    linarith only [h,d]

theorem hub_min30 (hp : Range30 p) (o : u∈hubSet) : energy (layout30 p) p ≤ energy u p := by
  rcases hub_dichotomy30 hp o with s|⟨b,l,m,n,_,_,d⟩
  · linarith only [s,hp.1]
  · linarith only [d,mul_nonneg hp.1.le (loss_nn30 p b l m n)]

theorem hub_character30 (hp : Range30 p) (o : u∈hubSet) :
    energy u p ≤ energy (layout30 p) p ↔ aligned30 p u := by
  constructor
  · intro h
    obtain ⟨b,l,m,n,_,t,q⟩:=hub_near30 (ε:=0) hp o (by simpa using h) (by linarith [hp.1])
    rw [zero_div] at q
    obtain ⟨rfl,rfl,rfl,rfl⟩:=loss_zero30 q
    exact t
  · intro a
    exact (Represents.energy_eq a p).symm.le

theorem unique30 (hp : Range30 p) {v : Output4} (hv : Valid30 p v) : v=site30 p := by
  obtain ⟨b,l,m,n⟩:=v
  change Region30 b l m n ∧ Interior b l m n ∧ Critical p b l m n at hv
  have g:=growth30 hp hv.1 hv.2.1 hv.2.2 (order30 hp)
  have e:=outer_growth30 hp (interior_order30 hv.2.1)
  have t : loss30 p b l m n≤0 := by
    unfold value30 at e
    have k : 0≤penalty30 b l m n (hub30 p) (low30 p) (mid30 p) (high30 p) := by
      unfold penalty30; positivity
    linarith only [k,e,g]
  obtain ⟨rfl,rfl,rfl,rfl⟩:=loss_zero30 t
  rfl

theorem continue30 (hp : Range29 p) : site30 p=site29 p :=
  (unique30 ⟨hp.1,by linarith [hp.2]⟩ (early30 hp)).symm

theorem best_hub30 (hp : Range30 p) (o : u∈hubSet) :
    (∀ v∈hubSet,energy u p≤energy v p) ↔ aligned30 p u := by
  constructor
  · exact fun h=>(hub_character30 hp o).mp (h _ (hub_mem30 hp))
  · exact fun h _ k=>((hub_character30 hp o).mpr h).trans (hub_min30 hp k)

#print axioms hub_dichotomy30
#print axioms hub_near30
#print axioms hub_character30
#print axioms unique30
#print axioms continue30
#print axioms best_hub30
end
end LimitPath
