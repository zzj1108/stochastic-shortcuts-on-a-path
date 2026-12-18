import Iterate30
import Witness32
import Gap32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

theorem rangeP : Range30 P := by norm_num [Range30,P]

def center : Output4 := (Ha,Hb,Hc,Hd)

theorem fixed_error : dist30 center (free30 P center) ≤ 1/(4*10^36) := by
  rw [near30]
  norm_num [center,free30,ga,gx,gy,gz,gl,gr,P,Ha,Hb,Hc,Hd,abs_le]

theorem center_close :
    Err4 (hub30 P) (low30 P) (mid30 P) (high30 P) Ha Hb Hc Hd (1/10^36) := by
  have b : Block30 center:=by norm_num [center,Block30,Cell30,Ha,Hb,Hc,Hd]
  have f : dist30 center (site30 P) ≤ 1/10^36 := by
    linarith only [residual30 rangeP b,fixed_error]
  rw [dist_comm30] at f
  have g:=near30.mp f
  simp only [center,abs_le] at g
  simp only [Err4,hub30,low30,mid30,high30,abs_le]
  exact ⟨⟨by linarith only [g],by linarith only [g]⟩,g.2⟩

theorem anchor_advantage : basePrice (data W) + 1/10^34 ≤ energy (layout30 P) P := by
  have q: Close (data (layout30 P)) (data H) (6*(1/10^36)):=data_close (near_triple center_close)
  rw [h_scores straight_area] at q
  rw [w_scores,←diagonal straight_area]
  linarith only [(abs_le.mp (base_diff q)).1,exact_margin]

theorem all_hubs {u : Trio} {x y z t : ℝ} (h : Band x y z t) (hu : u∈hubSet) :
    expected W (P+x) (P+y) (P+z) + 1/10^34 + 16/10^6*t ≤ expected u (P+x) (P+y) (P+z) := by
  have u₀:=bounded straight_area u
  have w₀:=bounded straight_area W
  rcases hub_dichotomy30 rangeP hu with q|⟨b,l,m,n,_,r,s⟩
  · apply far_gap h u₀ w₀
    rw [diagonal straight_area u]
    linarith only [q,P_ok.1,anchor_advantage]
  obtain ⟨d,f,j,k⟩:=choose_error b l m n (hub30 P) (low30 P) (mid30 P) (high30 P)
  have a : Close (data (triple b l m n)) (data H) (6*(d + 1/10^36)) :=
    data_close (near_triple (j.trans center_close))
  rw [h_scores straight_area] at a
  have b₁:=represented r (h_bracket.extend a)
  have w₁ : Test (data W) :=by rw [w_scores];exact w_test
  apply near_gap h u₀ w₀ b₁ w₁ f
  rw [diagonal straight_area u]
  have e : d^2/100 ≤ loss30 P b l m n := by
    unfold loss30 penalty30
    linarith only [k]
  have a₁:=mul_le_mul_of_nonneg_left e rangeP.1.le
  have a₂:=mul_le_mul_of_nonneg_right P_ok.1 (sq_nonneg d)
  linarith only [s,a₁,a₂,anchor_advantage]

#print axioms center_close
#print axioms anchor_advantage
#print axioms all_hubs
end Spread32
end
end LimitPath
