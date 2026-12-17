import StrictSites
import InnerLoss
import LastHub
import FiniteGap
import RecoveryHub
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p q : ℝ} {u v : Trio}

theorem hub_structure (hp : 0<p) (hq : p<1) (o : Best u p) (h : HasHub u) :
    ∃ a x y z, Represents u a x y z ∧ Interior a x y z := by
  have l : p<19/50:=lt_of_not_ge fun w=>no_hub w hq o h
  obtain ⟨j,a,x,y,z,k,r,e⟩:=hub_cases o.1 h
  cases j
  · have ax : a<x := by
      rcases k.2.1.lt_or_eq with t|t
      · exact t
      subst x
      apply False.elim
      apply not_mixed hp l k o
      rw [e]
      simp only [starC,if_true,Bool.false_eq_true,if_false,part,gain]
      ring
    have f : Best (triple a x y z) p := by
      refine ⟨outer_mem k,fun w g=>?_⟩
      rw [(r rfl).energy_eq];exact o.2 w g
    exact ⟨a,x,y,z,r rfl,strict_sites hp hq k ax f⟩
  · exact False.elim (not_mixed hp l k o (e p))

theorem hub_injective (hp : 0<p) (h1 : p<1) (ho : Best u p) (h : HasHub u)
    (g : 0<q) (t : q≤1) (v : Best u q) : p=q := by
  obtain ⟨a,x,y,z,r,i⟩:=hub_structure hp h1 ho h
  exact recover_outer i hp h1.le g t (stationary hp i (r.transfer i ho)) (stationary g i (r.transfer i v))

theorem hub_strict_loss (hp : 0<p) (h1 : p≤1) (ho : Best u p) (h : HasHub u)
    (g : 0<q) (t : q≤1) (ne : p≠q) (s : Best v q) : energy v q<energy u q := by
  apply lt_of_le_of_ne (s.2 u ho.1)
  intro f
  have k : Best u q:=⟨ho.1,fun w l=>by rw [← f];exact s.2 w l⟩
  rcases h1.lt_or_eq with r|r
  · exact ne (hub_injective hp r ho h g t k)
  · have m : q<1:=lt_of_le_of_ne t (by intro a;exact ne (r.trans a.symm))
    exact ne (hub_injective g m k h hp h1 ho).symm
#print axioms hub_structure
#print axioms hub_strict_loss
#print axioms orbit_low
#print axioms last_hub
#print axioms defeats_hubs
#print axioms finite_half
end
end LimitPath
