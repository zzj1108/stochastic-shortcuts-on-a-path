import SquaresHalf
import Exclusion
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p ε : ℝ} {n : ℕ} {v : Plan n 3}

def VertexHub (v : Plan n 3) : Prop := ∃ b : Fin n, ∀ i, (v i).1=b ∨ (v i).2=b
theorem drawn_hub (h : VertexHub v) : HasHub (draw v) := by
  obtain ⟨b,k⟩:=h
  refine ⟨pt n b.val,fun i=>?_⟩
  simp only [draw]
  rcases k i with e|e
  · left;rw [e]
  · right;rw [e]

theorem finite_gap (hp : 19/50≤p) (hq : p<1) (hn : 5≤n) (o : Near v p ε)
    (h : (2+39*p)/(n:ℝ)+ε≤margin p) : ¬VertexHub v := by
  intro g
  obtain ⟨w,f,r⟩:=defeats_hubs hp hq
  have t:=near_bound (r:=2) (by decide : 3≤2*2) hn (show Prob p from ⟨by linarith,hq.le⟩) o f
  norm_num at t
  have z : (2+3*p*(4*2+5))/(n:ℝ)=(2+39*p)/n:=by ring
  linarith only [t,h,z,r _ (drawn o.1) (drawn_hub g)]

theorem half_gap : ∃ w : Trio,w∈box 3 ∧ ∀ u : Trio, u∈box 3 → HasHub u →
    energy w (1/2)+303/200000<energy u (1/2) := by
  obtain ⟨w,f,g⟩:=tree_trial (b:=3/20) (p:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z : treeC (1/2) (1/2) (3/20)≤ -28075/100000-303/100000 := by
    norm_num [treeC,lineS,lineT,lineU,charge,gap3,part,gain]
  refine ⟨w,f,?_⟩
  intro u o h
  obtain ⟨j,a,x,y,d,k,_,l⟩:=hub_cases o h
  linarith only [l (1/2),certHalf j k,g,z]

theorem finite_half (hn : 14200≤n) (o : Near v (1/2) 0) : ¬VertexHub v := by
  intro h
  obtain ⟨w,f,r⟩:=half_gap
  have t:=near_bound (r:=2) (by decide : 3≤2*2) (by omega : 2*2+1≤n)
    (show Prob (1/2) from ⟨by norm_num,by norm_num⟩) o f
  have g : (14200:ℝ)≤n:=by exact_mod_cast hn
  have e : (2+3*(1/2)*(4*2+5))/(n:ℝ)≤303/200000 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<n)]
    linarith
  norm_num at t e
  linarith only [t,e,r _ (drawn o.1) (drawn_hub h)]
#print axioms finite_gap
#print axioms half_gap
#print axioms finite_half
end
end LimitPath
