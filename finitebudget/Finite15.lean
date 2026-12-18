import GridTransfer
import Comparisons15
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
variable {n : ℕ} {v : Plan n 3} {p ε : ℝ}

theorem mid_spread : Spread15 mid15 := by norm_num [Spread15,mid15]
theorem last_spread : Spread15 last15 := by norm_num [Spread15,last15]

theorem finite_window15 (hn : 100≤n) (l : 9/50≤p) (k : p≤highCut) (o : Near v p ε)
    (h : (2+9*p)/(n:ℝ)+ε≤p*(1/20000)) : ¬VertexHub v ∧ ¬VertexWide15 v := by
  have e : Prob p:=⟨by linarith,by linarith [cut_order]⟩
  have t : (2+6*p)/(n:ℝ)+ε≤p*(1/20000) := by
    apply le_trans _ h
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity)) le_rfl
  exact ⟨not_vertex_hub15 hn e o mid_spread (fun u g=>mid_bound l k u (Or.inl g)) t,
    not_vertex_wide15 hn e o mid_spread (fun u g=>mid_bound l k u (Or.inr g)) h⟩

theorem finite_window_exact (hn : 402223≤n) (l : 9/50≤p) (k : p≤highCut)
    (o : Near v p 0) : ¬VertexHub v ∧ ¬VertexWide15 v := by
  apply finite_window15 (by omega) l k o
  have z : (402223:ℝ)≤n:=by exact_mod_cast hn
  rw [add_zero,div_le_iff₀ (by linarith : (0:ℝ)<n)]
  linarith only [mul_le_mul_of_nonneg_left z (show 0≤p by linarith),l]

theorem quarter_vertex_hub15 (hn : 22876≤n) (o : Near v (1/4) 0) : ¬VertexHub v := by
  apply not_vertex_hub15 (by omega) ⟨by norm_num,by norm_num⟩ o last_spread quarter_hubs15
  have z : (22876:ℝ)≤n:=by exact_mod_cast hn
  rw [add_zero,div_le_iff₀ (by linarith : (0:ℝ)<n)]
  linarith

theorem quarter_vertex_wide15 (hn : 50000≤n) (o : Near v (1/4) 0) : ¬VertexWide15 v := by
  apply not_vertex_wide15 (by omega) ⟨by norm_num,by norm_num⟩ o last_spread quarter_wide15
  have z : (50000:ℝ)≤n:=by exact_mod_cast hn
  rw [add_zero,div_le_iff₀ (by linarith : (0:ℝ)<n)]
  linarith
#print axioms finite_window15
#print axioms finite_window_exact
#print axioms quarter_vertex_hub15
#print axioms quarter_vertex_wide15
end
end LimitPath
