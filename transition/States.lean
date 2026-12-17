import Anchor
import ContinuumMain
import Tails
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
abbrev Trio := Layout 3
abbrev Labels := List (Fin 3)
def score (u : Trio) (l : Labels) := area (metric u 0 l)
def S (u : Trio) := single (u 0)+single (u 1)+single (u 2)
def T (u : Trio) := score u [0,1]+score u [0,2]+score u [1,2]
def U (u : Trio) := score u [0,1,2]
def refCost (p : ℝ) := (1-p)^3*area base+(3*p*(1-p)^2+3*p^2*(1-p)+p^3)*single anchor

theorem expansion (u : Trio) (p : ℝ) :
    energy u p-refCost p = p*(1-p)^2*(S u-3*single anchor)+
      p^2*(1-p)*(T u-3*single anchor)+p^3*(U u-single anchor) := by
  rw [energy,show List.finRange 3=[0,1,2] from rfl]
  simp only [mean,refCost,S,T,U,score,single,onlyEdge,metric]
  ring

theorem below {u : Trio} {l : Labels} {i : Fin 3} (hi : i∈l) (x y : ℝ) :
    metric u 0 l x y ≤ onlyEdge (u i) x y :=
  largest (good _ _ le_rfl) (direct u 0 l) (uses u le_rfl l i hi) x y

theorem cheaper {u : Trio} {l : Labels} {i : Fin 3} (hi : i∈l) :
    score u l ≤ single (u i) := by
  have t := area_le (regular u l le_rfl) (edge_reg (u i)) (c:=0)
    (fun x y=>by rw [add_zero];exact below hi x y)
  simpa only [add_zero] using t

theorem far_edge {x y t : ℝ} (ht : 0≤t) (hx : x≤(1-t)/2) (hy : (1+t)/2≤y) :
    onlyEdge (center t) x y=y-x-t := by
  simp only [onlyEdge,center,ins,base,add_zero]
  rw [abs_of_nonpos (by linarith : x-y≤0),abs_of_nonpos (by linarith : x-(1-t)/2≤0),
      abs_of_nonpos (by linarith : (1+t)/2-y≤0),abs_of_nonpos (by linarith : x-(1+t)/2≤0),
      abs_of_nonpos (by linarith : (1-t)/2-y≤0)]
  rw [min_eq_left (by linarith : -(x-(1-t)/2) + -((1+t)/2-y) ≤ -(x-(1+t)/2) + -((1-t)/2-y)),
    min_eq_right (by linarith : -(x-(1-t)/2) + -((1+t)/2-y) ≤ -(x-y))]
  ring

def trial (s : ℝ) : Trio := fun i=>if i=0 then center (τ+s) else anchor
theorem trial_mem {s : ℝ} (h : 0≤s) (g : s≤1/10) : trial s ∈ box 3 := by
  apply mem_of_valid
  intro i
  unfold trial
  split
  · exact center_valid (by linarith [tau_bounds.1]) (by linarith [tau_bounds.2])
  · exact anchor_valid

theorem mixed {l : Labels} (h : (0 : Fin 3)∈l) {i : Fin 3} (hi : i∈l) (ne : i≠0)
    {s : ℝ} (hs : 0≤s) (ht : s≤1/10) :
    score (trial s) l + 9/200*s ≤ single anchor := by
  have a : trial s i=anchor := if_neg ne
  have b : trial s 0=center (τ+s) := if_pos rfl
  have m (x y : ℝ) : metric (trial s) 0 l x y≤onlyEdge anchor x y := by
    exact (below (u:=trial s) hi x y).trans_eq (by rw [a])
  have r (x y : ℝ) (hx : x≤3/20) (hy : 1-3/20≤y) :
      metric (trial s) 0 l x y+s ≤ onlyEdge anchor x y := by
    have q := below (u:=trial s) h x y
    rw [b,far_edge (by linarith [tau_bounds.1]) (by linarith [tau_bounds.2]) (by linarith [tau_bounds.2])] at q
    unfold anchor
    rw [far_edge (by linarith [tau_bounds.1]) (by linarith [tau_bounds.2]) (by linarith [tau_bounds.2])]
    linarith
  have z := rectangles (by norm_num : (0:ℝ)≤3/20) (by norm_num)
    (edge_reg anchor) (regular (trial s) l le_rfl) (inserted initial le_rfl _ _)
    (good _ _ le_rfl) m r
  unfold score single
  linarith only [z]

theorem trial_states {s : ℝ} (hs : 0≤s) (ht : s≤1/10) :
    S (trial s)-3*single anchor ≤ 3/8*s^2 ∧
    T (trial s)-3*single anchor ≤ -2*(9/200*s) ∧
    U (trial s)-single anchor ≤ -(9/200*s) := by
  have u : trial s 1=anchor := if_neg (by decide)
  have v : trial s 2=anchor := if_neg (by decide)
  have j := cheaper (u:=trial s) (i:=1) (l:=[1,2]) (by simp)
  rw [u] at j
  unfold S T U
  rw [u,v,show trial s 0=center (τ+s) from if_pos rfl]
  refine ⟨by linarith only [widen hs ht],?_,?_⟩
  · linarith only [j,mixed (l:=[0,1]) (by simp) (i:=1) (by simp) (by decide) hs ht,
      mixed (l:=[0,2]) (by simp) (i:=2) (by simp) (by decide) hs ht]
  · linarith only [mixed (l:=[0,1,2]) (by simp) (i:=1) (by simp) (by decide) hs ht]

theorem improvement {p : ℝ} (hp : Prob p) :
    energy (trial (p/10)) p + 9/2000*p^3 ≤ refCost p := by
  obtain ⟨x,y,z⟩ := trial_states (by linarith [hp.1] : 0≤p/10) (by linarith [hp.2])
  have g := hp.1
  have h := sub_nonneg.mpr hp.2
  have a := mul_le_mul_of_nonneg_left x (by positivity : 0≤p*(1-p)^2)
  have b := mul_le_mul_of_nonneg_left y (by positivity : 0≤p^2*(1-p))
  have c := mul_le_mul_of_nonneg_left z (by positivity : 0≤p^3)
  have d : 0≤p^3*(1-p)*(1+5*p) := by positivity
  linarith only [a,b,c,d,expansion (trial (p/10)) p]

theorem advantage {u : Trio} {p : ℝ} (hp : Prob p) (hu : Best u p) :
    energy u p+9/2000*p^3 ≤ refCost p := by
  have a := hu.2 _ (trial_mem (by linarith [hp.1] : 0≤p/10) (by linarith [hp.2]))
  linarith only [a,improvement hp]
#print axioms expansion
#print axioms mixed
#print axioms improvement
#print axioms advantage
end
end LimitPath
