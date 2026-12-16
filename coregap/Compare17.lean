import Energy16
import Trials
import AllOpen17
import Deterministic17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

theorem sums17 (o : shortLeft a b c d) :
    S (braid a b c d)=3*area base+lineS a b c d ∧
    T (braid a b c d)=3*area base+twoPart16 a b c d ∧
    U (braid a b c d)=area base+lineU a b c d := by
  obtain ⟨⟨ha,ab,bc,cd,hd⟩,l,r⟩:=o
  let w:=braid a b c d
  have s : S w=3*area base+lineS a b c d := by
    unfold S w lineS
    rw [braid0,braid1,braid2,part_cost ha (ab.trans bc) (cd.trans hd),
      part_cost ha ((ab.trans bc).trans cd) hd,part_cost (ha.trans ab) (bc.trans cd) hd]
    ring
  have L:=open_pair (show w 0=(a,c) from rfl) (show w 1=(a,d) from rfl)
    ha (ab.trans bc) cd hd
  have R:=open_pair (show flipped w 2=(1-d,1-b) from rfl)
    (show flipped w 1=(1-d,1-a) from rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [flip_score,score_swap,refl16,refl16] at R
  have M:=pair16 (show w 0=(a,c) from rfl) (show w 2=(b,d) from rfl)
    (by unfold safe16;repeat' first | constructor | linarith)
  rw [drift16,if_pos ab] at M
  have t : T w=3*area base+twoPart16 a b c d:=by
    unfold T twoPart16;rw [L,R,M];ring
  have h : ∀ u v : ℝ, fold16 u v u=0:=by
    intro u v;unfold fold16 part gain;rw [min_self,max_self];ring
  have g:=full16 ha ab bc cd hd ha ab cd hd
  rw [h,h,add_zero,add_zero] at g
  have z : U w=area base+lineU a b c d:=le_antisymm (braid_all ha ab bc cd hd) g
  exact ⟨s,t,z⟩

theorem witness17 :
    S last15.plan≤59914/10^5 ∧ T last15.plan≤49181/10^5 ∧ U last15.plan≤13181/10^5 := by
  obtain ⟨f,g,h⟩:=sums17 last15.h
  unfold Trial15.plan
  rw [f,g,h,straight_area]
  norm_num [last15,lineS,twoPart16,lineU,part,gain,tollIn]

theorem double_open17 {w : Trio} (v : w∈box 3) : 3*(14155/10^5)≤T w := by
  have q (i j : Fin 3) : 14155/10^5≤score w [i,j] :=
    (show (14155:ℝ)/10^5≤14155/100000 by norm_num).trans (low_num17.le.trans (pair17 (valid_of_mem v j) (valid_of_mem v i)))
  unfold T
  linarith only [q 0 1,q 0 2,q 1 2]

#print axioms witness17
#print axioms double_open17
end
end LimitPath
