import WideArea
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c d m l p : ℝ}
def pairSum (a b c d m l : ℝ) := 2*part a c+2*part c d+2*part b d+2*(charge m l-(m-b)^3/3)
theorem wide_exact (w : Wide a b c d) (z1 : a+c=2*m) (z2 : c-a=2*l) (p : ℝ) :
    braid a b c d∈box 3 ∧ energy (braid a b c d) p = area base+
    p*polyCost p (lineS a b c d) (pairSum a b c d m l) (lineU a b c d) := by
  have hw:=w
  have all:=all_exact w
  obtain ⟨ha,ab,bc,cd,hd,i,j,_⟩:=hw
  have ac:=ab.trans bc
  have c1:=cd.trans hd
  have b0:=ha.trans ab
  have bd:=bc.trans cd
  constructor
  · apply mem_of_valid
    intro n
    have z : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases z with rfl|rfl|rfl <;> simp only [braid0,braid1,braid2,valid] <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  let v:=braid a b c d
  have f : flipped v 2=(a,c) := by
    change (1-d,1-b)=(a,c)
    exact Prod.ext (by dsimp;linarith) (by dsimp;linarith)
  have g : flipped v 1=(a,d) := by
    change (1-d,1-a)=(a,d)
    exact Prod.ext (by dsimp;linarith) (by dsimp;linarith)
  have e:=open_pair f g ha ac cd hd
  rw [flip_score,score_swap] at e
  have o : part a c=part b d := by
    unfold part
    rw [show c-a=d-b by linarith,show a+c-1= -(b+d-1) by linarith,neg_sq]
  have w : score v [0,2]=area base+part a c+part b d+2*(charge m l-(m-b)^3/3) := by
    rw [score_swap];exact area_exact w z1 z2
  have t : T v=3*area base+pairSum a b c d m l := by
    unfold T pairSum
    rw [e,open_pair (show v 0=(a,c) by rfl) (show v 1=(a,d) by rfl) ha ac cd hd]
    linarith only [w,o]
  have s : S v=3*area base+lineS a b c d := by
    unfold S v lineS
    rw [braid0,braid1,braid2,part_cost ha ac c1,part_cost ha (ac.trans cd) hd,part_cost b0 bd hd]
    ring
  have q:=expansion v p
  rw [s,t] at q
  unfold refCost at q
  have u : U v=area base+lineU a b c d:=all
  change energy v p=_
  unfold polyCost
  rw [u] at q
  linarith only [q]

def admissible (a b : ℝ) : Prop := 0≤a ∧ a≤b ∧ 3*b≤1+a
def strip (a b : ℝ) := braid a b (1-b) (1-a)
def symS (a b : ℝ) := lineS a b (1-b) (1-a)
def symT (a b : ℝ) := pairSum a b (1-b) (1-a) ((1+a-b)/2) ((1-a-b)/2)
def symU (a b : ℝ) := lineU a b (1-b) (1-a)
def braidC (u v a b : ℝ) := (1-u)*(1-v)*symS a b+((u+v)/2-u*v)*symT a b+u*v*symU a b
theorem is_wide (o : admissible a b) : Wide a b (1-b) (1-a) := by
  obtain ⟨h,i,j⟩:=o;constructor <;> linarith
theorem formula (o : admissible a b) (p : ℝ) :
    strip a b∈box 3 ∧ energy (strip a b) p=area base+p*braidC p p a b := by
  obtain ⟨t,k⟩:=wide_exact (is_wide o) (m:=(1+a-b)/2) (l:=(1-a-b)/2) (by ring) (by ring) p
  refine ⟨t,k.trans ?_⟩
  unfold polyCost braidC symS symT symU;ring
#print axioms wide_exact
#print axioms formula
end
end LimitPath
