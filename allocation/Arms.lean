import TentCost
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def cubicInt (L s V W U J K : ℝ) : ℝ :=
  let h:=(L-s)/2
  let r:=(L+s)/2
  V*h^2+2*W*h+U*(r^3-h^3)/3+J*(r^2-h^2)/2+K*s

theorem Net.three {f : ℝ→ℝ} (n : Net m) (hs : 0≤s) (lo : s≤b-a) (w : m a b≤s)
    (hf : Continuous f) (V W U J K : ℝ)
    (l : ∀ x,a≤x → x≤b → m x a≤x-a → m x b≤x-a+s → x-a+s≤b-x →
      f x≤V*(x-a)+W)
    (k : ∀ x,a≤x → x≤b → m x a≤x-a → m x b≤b-x → x-a-(b-x)≤s → b-x-(x-a)≤s →
      f x≤U*(x-a)^2+J*(x-a)+K)
    (r : ∀ x,a≤x → x≤b → m x a≤b-x+s → m x b≤b-x → b-x+s≤x-a →
      f x≤V*(b-x)+W) :
    iv a b f ≤ cubicInt (b-a) s V W U J K := by
  let u:=(a+b-s)/2
  let v:=(a+b+s)/2
  have j : a≤u:=by unfold u;linarith
  have i : u≤v:=by unfold u v;linarith
  have t : v≤b:=by unfold v;linarith
  have left:=iv_quad hf j a 0 V W (by
    intro y hy ey
    rw [zero_mul,zero_add]
    exact l y hy (by linarith) (n.desc hy) ((n.ps.tri y a b).trans (add_le_add (n.desc hy) w)) (by unfold u at ey;linarith))
  have mid:=iv_quad hf i a U J K (by
    intro y hy ey
    have p:=j.trans hy
    have q:=ey.trans t
    exact k y p q (n.desc p) (n.asc q) (by unfold v at ey;linarith) (by unfold u at hy;linarith))
  have right:=iv_quad hf t b 0 (-V) W (by
    intro y hy ey
    have q : m b a≤s:=(n.ps.sym _ _).trans_le w
    apply (r y (by linarith) ey ((n.ps.tri y b a).trans (add_le_add (n.asc ey) q))
      (n.asc ey) (by unfold v at hy;linarith)).trans_eq
    ring)
  rw [iv_add hf a u b,iv_add hf u v b]
  apply (add_le_add left (add_le_add mid right)).trans_eq
  unfold u v cubicInt
  ring

def selfCost (L s : ℝ) := L^3/3-(L-s)^3/12
def crossCost (L Y s : ℝ) := L*Y*(L+Y)/4+L*Y*s/2-(L+Y)*s^2/4+s^3/6

theorem Net.same (n : Net m) (hs : 0≤s) (lo : s≤b-a) (hi : b-a≤1) (w : m a b≤s) :
    tile m a b a b ≤ selfCost (b-a) s := by
  have bound (x A B : ℝ) (i : a≤x) (j : x≤b)
      (h : m x a≤A) (g : m x b≤B) (t : 0≤A) (z : 0≤B) (k : A≤x-a) (q : B≤b-x) :
      panel m a b x≤tent (x-a) A 0 + tent (b-x) 0 B := by
    have e : m x x≤0:=(n.ps.zero x).le
    unfold panel
    rw [iv_add (n.reg.row x).cont a x b]
    exact add_le_add (n.tent_bound h e (by linarith) (by linarith))
      (n.tent_bound e g (by linarith) (by linarith))
  let L:=b-a
  let W:=L^2/4+L*s/2-s^2/4
  apply le_trans (b:=cubicInt L s (-s) W 1 (-L) (L^2/2))
  · apply n.three hs lo w (n.panel_cont (by linarith) hi)
    · intro y i j h g e
      apply (bound y (y-a) (y-a+s) i j h g (by linarith) (by linarith) le_rfl e).trans_eq
      unfold tent W L;ring
    · intro y i j h g _ _
      apply (bound y (y-a) (b-y) i j h g (by linarith) (by linarith) le_rfl le_rfl).trans_eq
      unfold tent L;ring
    · intro y i j h g e
      apply (bound y (b-y+s) (b-y) i j h g (by linarith) (by linarith) (by linarith) le_rfl).trans_eq
      unfold tent W L;ring
  · unfold cubicInt W L selfCost;exact le_of_eq (by ring)
#print axioms Net.same
end
end LimitPath
