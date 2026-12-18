import LeftGap34
import RightGap34
import Merge34
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33


variable {X Y : Site} {p q : Rate} {u : Trio}
theorem assignment_gaps (hp : Tube p) (x : Outer X) (w : Win (wire X) p) :
    8/100000 ≤ Split33.left (data (wire X)) (p 1) ∧
    3/1000 ≤ Split33.right (data (wire X)) (p 0) := by
  obtain ⟨r,h⟩:=hp
  have t:=track h x w
  exact ⟨left_gap h.1 (h.2 1) t,right_gap h.1 (h.2 0) t⟩

theorem assigned (hp : Tube p) (r : Outer X) (w : Win (wire X) p) : Split33.Sorted p := by
  obtain ⟨a,b⟩:=assignment_gaps hp r w
  constructor
  · have k:=sub_nonpos.mpr (w.compare_swap (Equiv.swap 0 2))
    rw [swap02] at k
    by_contra! h
    exact (not_lt.mpr k) (mul_pos (sub_pos.mpr h) (by linarith only [a]))
  · have k:=sub_nonpos.mpr (w.compare_swap (Equiv.swap 2 1))
    rw [swap21] at k
    by_contra! h
    exact (not_lt.mpr k) (mul_pos (sub_pos.mpr h) (by linarith only [b]))

#print axioms assigned
#print axioms assignment_gaps

theorem decompose (hp : Tube p) (w : Win u p) :
    ∃ X : Site, ∃ t : Bool × Label18, Inner X ∧ rep18 (wire X) t=u ∧
      Win (wire X) (p ∘ t.2.symm) ∧ Split33.Sorted (p ∘ t.2.symm) := by
  obtain ⟨X,t,x,e,v⟩:=collapse34 hp w
  have g:=hp.perm t.2.symm
  obtain ⟨r,h⟩:=g
  exact ⟨X,t,track_inner h.1 (track h x v),e,v,assigned ⟨r,h⟩ x v⟩

#print axioms decompose

end Tube34
end
end LimitPath
