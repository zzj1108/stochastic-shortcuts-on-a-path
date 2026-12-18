import Edge16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def twoPart16 (a b c d : ℝ) :=
  2*part a c+2*part c d+(b-a)*tollIn a c d (b-a)+part a b+part b d

def quart16 (a b c d : ℝ) :=
  (9*lineS a b c d+3*twoPart16 a b c d+lineU a b c d)/16

theorem quarter16 (o : shortLeft a b c d) :
    energy (braid a b c d) (1/4)=area base+quart16 a b c d/4 := by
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
  have j:=expansion w (1/4)
  rw [s,t,z] at j
  unfold refCost at j
  change energy w (1/4)=_
  unfold quart16
  linarith only [j]
#print axioms quarter16
end
end LimitPath
