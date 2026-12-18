import Energy16
import HubData32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

def W := braid Wa Wb Wc Wd

theorem w_ok : shortLeft Wa Wb Wc Wd := by
  norm_num [shortLeft,Ordered4,Wa,Wb,Wc,Wd]

theorem w_box : W∈box 3 := by
  apply mem_of_valid
  intro i
  have h : i=0 ∨ i=1 ∨ i=2:=by omega
  rcases h with rfl|rfl|rfl <;> norm_num [W,braid0,braid1,braid2,Wa,Wb,Wc,Wd,valid]

theorem w_separate : ¬HasHub W := by
  rintro ⟨b,h⟩
  have f:=h 0
  have g:=h 2
  simp only [W,braid0,braid2,Wa,Wb,Wc,Wd] at f g
  rcases f with f|f <;> rcases g with g|g <;> linarith only [f,g]

theorem w_formula {a b c d : ℝ} (o : shortLeft a b c d) :
    data (braid a b c d) =
    ⟨1/3+part a c,1/3+part a d,1/3+part b d,1/3+part a c+part c d,
     1/3+part a c+part c d+(b-a)*tollIn a c d (b-a),
     1/3+part b d+part a b,1/3+lineU a b c d⟩ := by
  obtain ⟨⟨ha,ab,bc,cd,hd⟩,l,r⟩:=o
  let w:=braid a b c d
  have L:=open_pair (show w 0=(a,c) from rfl) (show w 1=(a,d) from rfl)
    ha (ab.trans bc) cd hd
  have R:=open_pair (show flipped w 2=(1-d,1-b) from rfl)
    (show flipped w 1=(1-d,1-a) from rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [flip_score,score_swap,refl16,refl16] at R
  have M:=pair16 (show w 0=(a,c) from rfl) (show w 2=(b,d) from rfl)
    (by unfold safe16;repeat' first | constructor | linarith)
  rw [drift16,if_pos ab] at M
  have h : ∀ u v : ℝ, fold16 u v u=0:=by
    intro u v;unfold fold16 part gain;rw [min_self,max_self];ring
  have g:=full16 ha ab bc cd hd ha ab cd hd
  rw [h,h,add_zero,add_zero] at g
  have z : U w=area base+lineU a b c d:=le_antisymm (braid_all ha ab bc cd hd) g
  change data w=_
  unfold data
  rw [L,R,M,z]
  unfold w
  rw [braid0,braid1,braid2,part_cost ha (ab.trans bc) (cd.trans hd),
      part_cost ha ((ab.trans bc).trans cd) hd,part_cost (ha.trans ab) (bc.trans cd) hd,straight_area]

theorem w_scores : data W = Wtab := by
  rw [W,w_formula w_ok]
  norm_num [lineU,tollIn,part,gain,Wtab,Wa,Wb,Wc,Wd]

theorem h_ok : H ∈ hubSet := by
  apply outer_hub
  norm_num [Ordered4,Ha,Hb,Hc,Hd]

#print axioms w_scores
#print axioms w_separate
#print axioms h_ok
end Spread32
end
end LimitPath
