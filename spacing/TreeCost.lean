import CrossArea
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c d l p : ℝ}

def braid (a b c d : ℝ) : Trio := fun i=>if i=0 then (a,c) else if i=1 then (a,d) else (b,d)
theorem braid0 (a b c d : ℝ) : braid a b c d 0=(a,c) := rfl
theorem braid1 (a b c d : ℝ) : braid a b c d 1=(a,d) := rfl
theorem braid2 (a b c d : ℝ) : braid a b c d 2=(b,d) := rfl

def lineS (a b c d : ℝ) := part a c+part a d+part b d
def lineT (a b c d l : ℝ) := 2*part a c+2*part c d+2*part b d+2*charge b l
def lineU (a b c d : ℝ) := part a b+part b c+part c d
def polyCost (p s t u : ℝ) := (1-p)^2*s+p*(1-p)*t+p^2*u

theorem braid_all (ha : 0≤a) (ab : a≤b) (bc : b≤c) (cd : c≤d) (hd : d≤1) :
    U (braid a b c d)≤area base+lineU a b c d := by
  let v:=braid a b c d
  let s : Labels:=[0,1,2]
  let m:=metric v 0 s
  have t:=good v s (le_refl (0:ℝ))
  have f : m a c≤0:=uses v le_rfl s 0 (by simp [s])
  have g : m a d≤0:=uses v le_rfl s 1 (by simp [s])
  have j : m b d≤0:=uses v le_rfl s 2 (by simp [s])
  have h : ∀ i∈s,m (triple a b c d i).1 (triple a b c d i).2≤0 := by
    intro i hi
    simp [s] at hi
    rcases hi with rfl|rfl|rfl
    · change m a b≤0
      have e:=t.tri a d b
      rw [t.sym d b] at e
      exact e.trans (by change m a d+m b d≤0;linarith)
    · exact f
    · exact g
  have w:=area_le (regular v s le_rfl) (regular (triple a b c d) s le_rfl)
    (c:=0) (fun x y=>by rw [add_zero];exact maximal _ _ t (direct v 0 s) h x y)
  change U (braid a b c d)≤U (triple a b c d)+0 at w
  rw [open_triple ha ab bc cd hd] at w
  unfold lineU;linarith only [w]

theorem braid_bound (ha : 0≤a) (hd : d≤1) (hl : 0≤l)
    (i : b=a+l) (j : c=b+l) (k : d=c+l) (r : b+c=1) (hp : 0≤p) (hq : p≤1) :
    braid a b c d∈box 3 ∧ energy (braid a b c d) p ≤ area base+
    p*polyCost p (lineS a b c d) (lineT a b c d l) (lineU a b c d) := by
  have ab : a≤b:=by linarith
  have bc : b≤c:=by linarith
  have cd : c≤d:=by linarith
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
  have w : score v [0,2]≤area base+part a c+part b d+2*charge b l := by
    rw [score_swap];exact cross_area ha hd hl i j k r
  have t : T v≤3*area base+lineT a b c d l := by
    unfold T lineT
    rw [e,open_pair (show v 0=(a,c) by rfl) (show v 1=(a,d) by rfl) ha ac cd hd]
    linarith only [w,o]
  have s : S v=3*area base+lineS a b c d := by
    unfold S v lineS
    rw [braid0,braid1,braid2,part_cost ha ac c1,part_cost ha (ac.trans cd) hd,part_cost b0 bd hd]
    ring
  have q:=expansion v p
  rw [s] at q
  unfold refCost at q
  have u : U v≤area base+lineU a b c d:=braid_all ha ab bc cd hd
  change energy v p≤_
  unfold polyCost
  linarith only [q,mul_le_mul_of_nonneg_left t (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hq)),
    mul_le_mul_of_nonneg_left u (by positivity : 0≤p^3)]
#print axioms braid_bound
end
end LimitPath
