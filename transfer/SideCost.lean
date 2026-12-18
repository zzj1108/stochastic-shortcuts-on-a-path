import TentCost
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def endsAt (a b u : ℝ) := u=a ∨ u=b
def meets (m : D) (a b u : ℝ) := m u a≤0 ∨ m u b≤0

def flange (Y L s : ℝ) := Y^2*L/2+Y*tent L 0 s
def outerPair (Y L s : ℝ) := Y*L*((Y+L)/2+s)

theorem tail_int {u : ℝ} {f : ℝ→ℝ} (i : a≤b) (e : endsAt a b u)
    (hf : Continuous f) (V W : ℝ)
    (h : ∀ x,a≤x → x≤b → f x≤V*base x u+W) :
    iv a b f≤V*(b-a)^2/2+W*(b-a) := by
  rcases e with h|h <;> subst u
  · apply (iv_quad hf i a 0 V W ?_).trans_eq
    · ring
    intro x l r
    have g:=h x l r
    rw [base,abs_of_nonneg (sub_nonneg.mpr l)] at g
    exact g.trans_eq (by ring)
  · apply (iv_quad hf i b 0 (-V) W ?_).trans_eq
    · ring
    intro x l r
    have g:=h x l r
    rw [base,abs_of_nonpos (sub_nonpos.mpr r)] at g
    exact g.trans_eq (by ring)

theorem Net.to_end {u : ℝ} (n : Net m) (i : a≤b) (e : endsAt a b u) (x : ℝ) :
    panel m a b x≤(b-a)*m x u+(b-a)^2/2 := by
  apply le_trans (tail_int i e (n.reg.row x).cont 1 (m x u) ?_)
  · exact le_of_eq (by ring)
  intro y _ _
  rw [one_mul,add_comm,show base y u=base u y from initial.sym _ _]
  exact (n.ps.tri _ _ _).trans (add_le_add (le_refl _) (n.walk u y))

theorem Net.tail_tail {u v : ℝ} (n : Net m) (i : a≤b) (e : endsAt a b u)
    (j : c≤d) (g : endsAt c d v) (hi : d-c≤1) (w : m u v≤s) :
    tile m a b c d≤outerPair (b-a) (d-c) s := by
  apply le_trans (tail_int i e (n.panel_cont j hi) (d-c) ((d-c)*s+(d-c)^2/2) ?_)
  · unfold outerPair;exact le_of_eq (by ring)
  intro z _ _
  have h:=mul_le_mul_of_nonneg_left
    ((n.ps.tri z u v).trans (add_le_add (n.walk z u) w)) (sub_nonneg.mpr j)
  linarith only [n.to_end j g z,h]

theorem Net.along {u : ℝ} (n : Net m) (h : meets m a b u) (hs : 0≤s)
    (w : m a b≤s) (l : s≤b-a) :
    panel m a b u≤tent (b-a) 0 s := by
  rcases h with h|h
  · have k : m u b≤s:=by linarith only [n.ps.tri u a b,h,w]
    exact n.tent_bound h k (by linarith) (by linarith)
  · have k : m u a≤s:=by linarith only [n.ps.tri u b a,h,w,n.ps.sym a b]
    exact (n.tent_bound k h (by linarith) (by linarith)).trans_eq (by unfold tent;ring)

theorem Net.tail_arm {u : ℝ} (n : Net m) (i : a≤b) (e : endsAt a b u)
    (h : meets m c d u) (hs : 0≤s) (w : m c d≤s) (l : s≤d-c) (hi : d-c≤1) :
    tile m a b c d≤flange (b-a) (d-c) s := by
  have j : c≤d:=by linarith
  apply le_trans (tail_int i e (n.panel_cont j hi) (d-c) (tent (d-c) 0 s) ?_)
  · unfold flange;exact le_of_eq (by ring)
  intro z _ _
  have f:=iv_dom j (n.reg.row z).cont (continuous_const.add (n.reg.row u).cont)
    (fun y _ _=> (n.ps.tri z u y).trans (add_le_add (n.walk z u) (le_refl _)))
  unfold iv at f
  rw [integral_add (continuous_const.intervalIntegrable _ _) ((n.reg.row u).cont.intervalIntegrable _ _),
    integral_const,smul_eq_mul] at f
  exact f.trans (add_le_add (le_refl _) (n.along h hs w l))

theorem Net.arm_tail {u : ℝ} (n : Net m) (j : c≤d) (e : endsAt c d u) (hi : d-c≤1)
    (h : meets m a b u) (hs : 0≤s) (w : m a b≤s) (l : s≤b-a) :
    tile m a b c d≤flange (d-c) (b-a) s := by
  have i : a≤b:=by linarith
  have f : iv a b (panel m c d)≤ iv a b (fun z=>(d-c)*m u z+(d-c)^2/2) := by
    apply iv_dom i (n.panel_cont j hi) ((continuous_const.mul (n.reg.row u).cont).add continuous_const)
    intro z _ _
    rw [n.ps.sym u z]
    exact n.to_end j e z
  have g:=mul_le_mul_of_nonneg_left (n.along h hs w l) (sub_nonneg.mpr j)
  unfold iv at f
  rw [integral_add ((continuous_const.mul (n.reg.row u).cont).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_const_mul,integral_const,smul_eq_mul] at f
  unfold panel iv at g
  unfold tile iv flange
  linarith only [g,f]
#print axioms Net.tail_tail
#print axioms Net.tail_arm
#print axioms Net.arm_tail
end
end LimitPath
