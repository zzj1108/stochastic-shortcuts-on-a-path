import Competitor29
import Recovery29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p r ε : ℝ} {u : Trio}

def aligned29 (p : ℝ) (u : Trio) :=
  Represents u (hub29 p) (low29 p) (mid29 p) (high29 p)

theorem energy29 (hp : Range29 p) : energy (layout29 p) p=area base+p*value29 p :=
  closed_form (interior29 hp) p

theorem hub_mem29 (hp : Range29 p) : layout29 p ∈ hubSet := outer_hub (order29 hp)

theorem hub_dichotomy29 (hp : Range29 p) (o : u∈hubSet) :
    energy (layout29 p) p + p/250 < energy u p ∨
    ∃ b l m n, Ordered4 b l m n ∧ Represents u b l m n ∧
      energy (layout29 p) p + p*loss29 p b l m n ≤ energy u p := by
  obtain ⟨t,b,l,m,n,s,v,g⟩:=hub_cases o.1 o.2
  cases t
  · right
    refine ⟨b,l,m,n,s,v rfl,?_⟩
    rw [energy29 hp,g p,outer_eq29]
    linarith only [mul_le_mul_of_nonneg_left (outer_growth29 hp s) hp.1.le]
  · left
    rw [energy29 hp,g p]
    linarith only [mul_lt_mul_of_pos_left (inner_loss29 hp s) hp.1]

theorem hub_near29 (hp : Range29 p) (o : u∈hubSet)
    (h : energy u p ≤ energy (layout29 p) p + ε) (e : ε ≤ p/250) :
    ∃ b l m n, Ordered4 b l m n ∧ Represents u b l m n ∧ loss29 p b l m n ≤ ε/p := by
  rcases hub_dichotomy29 hp o with s|⟨b,l,m,n,i,g,d⟩
  · linarith
  · refine ⟨b,l,m,n,i,g,(le_div_iff₀ hp.1).mpr ?_⟩
    linarith only [h,d]

theorem hub_min29 (hp : Range29 p) (o : u∈hubSet) : energy (layout29 p) p ≤ energy u p := by
  rcases hub_dichotomy29 hp o with s|⟨b,l,m,n,_,_,d⟩
  · linarith only [s,hp.1]
  · linarith only [d,mul_nonneg hp.1.le (loss_nn29 p b l m n)]

theorem hub_character29 (hp : Range29 p) (o : u∈hubSet) :
    energy u p ≤ energy (layout29 p) p ↔ aligned29 p u := by
  constructor
  · intro h
    obtain ⟨b,l,m,n,_,t,q⟩:=hub_near29 (ε:=0) hp o (by simpa using h) (by linarith [hp.1])
    rw [zero_div] at q
    obtain ⟨rfl,rfl,rfl,rfl⟩:=loss_zero29 q
    exact t
  · intro a
    exact (Represents.energy_eq a p).symm.le

theorem narrow_range29 (hp : Narrow p) : Range29 p := ⟨hp.1,by linarith [hp.2]⟩

theorem best29 (hp : Narrow p) : Best (layout29 p) p := by
  obtain ⟨v,o⟩:=best_exists 3 p
  have r:=narrow_range29 hp
  have s : v∈hubSet := ⟨o.1,common_has (stable hp o)⟩
  exact ⟨(hub_mem29 r).1,fun t h=>(hub_min29 r s).trans (o.2 t h)⟩

theorem classify29 (hp : Narrow p) (h : u∈box 3) :
    Best u p ↔ aligned29 p u := by
  constructor
  · intro o
    have s : u∈hubSet := ⟨o.1,common_has (stable hp o)⟩
    exact (hub_character29 (narrow_range29 hp) s).mp (o.2 _ (best29 hp).1)
  · intro a
    refine ⟨h,fun t e=>?_⟩
    exact (Represents.energy_eq a p).symm.trans_le ((best29 hp).2 t e)

theorem best_spacing29 (hp : Narrow p) (o : Best u p) :
    Four23 u r ↔ r<spacing29 p :=
  gap_exact29 (narrow_range29 hp) ((classify29 hp o.1).mp o)

#print axioms hub_dichotomy29
#print axioms hub_near29
#print axioms hub_character29
#print axioms best29
#print axioms classify29
#print axioms best_spacing29
end
end LimitPath
