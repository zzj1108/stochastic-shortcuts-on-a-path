import ThetaBound
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d p : ℝ} {m : D}

def shortT (a b c d : ℝ) := thetaCost a (1-d) (b-a) (c-b) (d-c) (b-a)-1/3+
    part a c+part c d+part a b+part b d

def skewC (u v a b c d : ℝ) :=
  (1-u)*(1-v)*lineS a b c d+((u+v)/2-u*v)*shortT a b c d+u*v*lineU a b c d

def shortLeft (a b c d : ℝ) := Ordered4 a b c d ∧ b-a≤c-b ∧ b-a≤d-c

theorem reflected_part (a b : ℝ) : part (1-b) (1-a)=part a b := by
  unfold part gain;ring

theorem skew_pair (o : shortLeft a b c d) :
    T (braid a b c d) ≤ 3*area base+shortT a b c d := by
  obtain ⟨g,k,r⟩:=o
  let v:=braid a b c d
  let m:=metric v 0 [0,2]
  have n : Net m:=⟨good v [0,2] le_rfl,direct v 0 [0,2]⟩
  have u : m a c≤0:=uses v le_rfl [0,2] 0 (by simp)
  have w : m b d≤0:=uses v le_rfl [0,2] 2 (by simp)
  have ab:=g.2.1
  have t : score v [0,2]≤thetaCost a (1-d) (b-a) (c-b) (d-c) (b-a) :=
    n.theta g u w (sub_nonneg.mpr ab) le_rfl k r (n.asc ab)
  obtain ⟨ha,_,bc,cd,hd⟩:=g
  have e:=open_pair (show flipped v 2=(1-d,1-b) from rfl)
    (show flipped v 1=(1-d,1-a) from rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [flip_score,score_swap,reflected_part,reflected_part] at e
  change T v≤_
  unfold T shortT
  rw [e,open_pair (show v 0=(a,c) from rfl) (show v 1=(a,d) from rfl) ha (ab.trans bc) cd hd]
  linarith only [t,straight_area]

theorem skew_bound (o : shortLeft a b c d) (hp : 0≤p) (hq : p≤1) :
    braid a b c d∈box 3 ∧ energy (braid a b c d) p ≤ area base+p*skewC p p a b c d := by
  have t:=skew_pair o
  obtain ⟨⟨ha,ab,bc,cd,hd⟩,_⟩:=o
  constructor
  · apply mem_of_valid
    intro n
    have z : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases z with rfl|rfl|rfl <;> simp only [braid0,braid1,braid2,valid] <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  let v:=braid a b c d
  have ac:=ab.trans bc
  have s : S v=3*area base+lineS a b c d := by
    unfold S v lineS
    rw [braid0,braid1,braid2,part_cost ha ac (cd.trans hd),part_cost ha (ac.trans cd) hd,
      part_cost (ha.trans ab) (bc.trans cd) hd]
    ring
  have q:=expansion v p
  rw [s] at q
  unfold refCost at q
  have u : U v≤area base+lineU a b c d:=braid_all ha ab bc cd hd
  change T v≤_ at t
  change energy v p≤_
  unfold skewC
  linarith only [q,mul_le_mul_of_nonneg_left t (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hq)),
    mul_le_mul_of_nonneg_left u (by positivity : 0≤p^3)]
#print axioms skew_pair
#print axioms skew_bound
end
end LimitPath
