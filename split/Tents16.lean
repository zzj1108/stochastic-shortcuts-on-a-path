import Base16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

theorem Net.exit16 (n : Net m) (g : Empty16 m a b)
    (i : a≤x) (j : x≤b) (r : out16 a b y) :
    m x y=min (x-a+m a y) (b-x+m b y) :=
  le_antisymm (le_min ((n.ps.tri x a y).trans (add_le_add (n.desc i) le_rfl))
      ((n.ps.tri x b y).trans (add_le_add (n.asc j) le_rfl))) (g x y i j r)

theorem Net.row16 (n : Net m) (g : Empty16 m a b) (o : a≤b) (r : out16 a b x) :
    panel m a b x=tent (b-a) (m a x) (m b x) := by
  let t:=(a+b+m b x-m a x)/2
  have l : a≤t :=by unfold t;linarith only [n.ps.tri a b x,n.asc o]
  have h : t≤b :=by unfold t;linarith only [n.ps.tri b a x,n.desc o]
  have f : iv a t (m x)=iv a t (fun y=>1*y+(m a x-a)) := by
    apply on_segment l
    intro y hy u
    rw [n.ps.sym,n.exit16 g hy (u.trans h) r,min_eq_left (by unfold t at u;linarith)]
    ring
  have k : iv t b (m x)=iv t b (fun y=>(-1)*y+(m b x+b)) := by
    apply on_segment h
    intro y u hy
    rw [n.ps.sym,n.exit16 g (l.trans u) hy r,min_eq_right (by unfold t at u;linarith)]
    ring
  unfold panel
  rw [iv_add (n.reg.row x).cont a t b,f,k,affine_iv,affine_iv]
  unfold tent t;ring

theorem quad16 {f : ℝ→ℝ} (hf : Continuous f) (l : a≤b) (z A B C : ℝ)
    (e : ∀ t,a≤t → t≤b → f t = A*(t-z)^2+B*(t-z)+C) :
    iv a b f = A*((b-z)^3-(a-z)^3)/3+B*((b-z)^2-(a-z)^2)/2+C*(b-a) := by
  refine le_antisymm (iv_quad hf l z A B C fun t u v=>(e t u v).le) ?_
  have h:=iv_quad (f:=fun t=> -f t) hf.neg l z (-A) (-B) (-C) (by
    intro t u v;dsimp only;rw [e t u v];exact le_of_eq (by ring))
  unfold iv at *
  rw [integral_neg] at h
  linarith only [h]

def self16 (L s : ℝ) := L^3/3-(L-s)^3/12

theorem same16 {ι : Type} {w : ι → Edge} {k : List ι} (v : Blank16 w k a b)
    (o : a≤b) (hi : b-a≤1) :
    tile (metric w 0 k) a b a b=self16 (b-a) (metric w 0 k a b) := by
  let m:=metric w 0 k
  let s:=m a b
  have n : Net m:=⟨good w k le_rfl,direct w 0 k⟩
  have g : Empty16 m a b:=vacant16 v
  have line (z : ℝ) (i : a≤z) (j : z≤b) :
      panel m a b z=tent (z-a) (min (z-a) (b-z+s)) 0 + tent (b-z) 0 (min (z-a+s) (b-z)) := by
    have e:=n.row16 (vacant16 (v.sub le_rfl j)) i (x:=z) (Or.inr le_rfl)
    have f:=n.row16 (vacant16 (v.sub i le_rfl)) j (x:=z) (Or.inl le_rfl)
    rw [n.ps.zero,n.ps.sym a z,n.exit16 g i j (y:=a) (Or.inl le_rfl),n.ps.zero,n.ps.sym b a,add_zero] at e
    rw [n.ps.zero,n.ps.sym b z,n.exit16 g i j (y:=b) (Or.inr le_rfl),n.ps.zero,add_zero] at f
    exact (iv_add (n.reg.row z).cont a z b).trans (congrArg₂ (· + ·) e f)
  let u:=(a+b-s)/2
  let t:=(a+b+s)/2
  let L:=b-a
  let F:=panel m a b
  have z0 : 0≤s:=n.ps.pos .. 
  have z1 : s≤b-a:=n.asc o
  have l : a≤u:=by unfold u;linarith
  have h : u≤t:=by unfold u t;linarith
  have r : t≤b:=by unfold t;linarith
  have hf : Continuous F:=n.panel_cont o hi
  let W:=L^2/4+L*s/2-s^2/4
  have l1:=quad16 hf l a 0 (-s) W (by
    intro z i j
    unfold F
    rw [line z i (j.trans (h.trans r)),min_eq_left (by unfold u at j;linarith : z-a≤b-z+s),
      min_eq_left (by unfold u at j;linarith : z-a+s≤b-z)]
    unfold W tent L;ring)
  have l2:=quad16 hf h a 1 (-L) (L^2/2) (by
    intro z i j
    unfold F
    rw [line z (l.trans i) (j.trans r),min_eq_left (by unfold t at j;linarith : z-a≤b-z+s),
      min_eq_right (by unfold u at i;linarith : b-z≤z-a+s)]
    unfold tent L;ring)
  have l3:=quad16 hf r b 0 s W (by
    intro z i j
    unfold F
    rw [line z ((l.trans h).trans i) j,min_eq_right (by unfold t at i;linarith : b-z+s≤z-a),
      min_eq_right (by unfold t at i;linarith : b-z≤z-a+s)]
    unfold W tent L;ring)
  change iv a b F=self16 (b-a) s
  rw [iv_add hf a u b,iv_add hf u t b,l1,l2,l3]
  unfold W u t L self16;ring
#print axioms same16
end
end LimitPath
