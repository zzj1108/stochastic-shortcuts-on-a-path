import RealBranch29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p : ℝ} {w : Output4}

theorem posterior29 (hp : 0≤p) (hq : p≤1/8) (h : Box29 (embed29 w)) :
    ‖w-realBranch29 p‖ ≤ ‖w-map28 p w‖/(1-31/4*p) := by
  have e:=(coe_norm29 hp).le.trans (hq.trans (by norm_num : (1/8:ℝ)≤251/2000))
  have b:=(disk_spec29 e).1
  rw [←real_spec29 hp hq] at b
  have l:=disk_lip29 e h b
  rw [bridge29,bridge29,real_fixed29 hp hq,←embed_sub29,←embed_sub29,
    norm_embed29,norm_embed29,coe_norm29 hp] at l
  rw [le_div_iff₀ (by linarith : 0<1-31/4*p)]
  have s:=dist_triangle w (map28 p w) (realBranch29 p)
  simp only [dist_eq_norm] at s
  linarith only [l,s]

#print axioms posterior29
end
end LimitPath
