import Tents16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def rect16 (L W A B C F : ℝ) :=
  let t:=L+(C-A+F-B)/2
  L*W^2/4+W*(tent L A C+tent L B F)/2-
    (t*(A-B)^2/2+(2*L-t)*(C-F)^2/2-|A-B-C+F|^3/12)/4

theorem half16 {f : ℝ→ℝ} (hf : Continuous f) (A B C F W : ℝ)
    (h : A-C≤b-a) (_i : C-A≤b-a) (_j : B-F≤b-a) (k : F-B≤b-a)
    (o : 0≤A-B-C+F)
    (e : ∀ x,a≤x → x≤b →
      f x=tent W (min (x-a+A) (b-x+C)) (min (x-a+B) (b-x+F))) :
    iv a b f=rect16 (b-a) W A B C F := by
  let u:=(a+b+C-A)/2
  let v:=(a+b+F-B)/2
  let L:=b-a
  have l : a≤u:=by unfold u;linarith
  have m : u≤v:=by unfold u v;linarith
  have r : v≤b:=by unfold v;linarith
  have g:=quad16 hf l a 0 W (tent W A B) (by
    intro x t p
    rw [e x t (p.trans (m.trans r)),min_eq_left (by unfold u at p;linarith : x-a+A≤b-x+C),
      min_eq_left (by unfold u at p;linarith : x-a+B≤b-x+F)]
    unfold tent;ring)
  have w:=quad16 hf m a (-1) (L+C-B) (tent W (L+C) B) (by
    intro x t p
    rw [e x (l.trans t) (p.trans r),min_eq_right (by unfold u at t;linarith : b-x+C≤x-a+A),
      min_eq_left (by unfold v at p;linarith : x-a+B≤b-x+F)]
    unfold L tent;ring)
  have z:=quad16 hf r b 0 (-W) (tent W C F) (by
    intro x t p
    rw [e x ((l.trans m).trans t) p,min_eq_right (by unfold v at t;linarith : b-x+C≤x-a+A),
      min_eq_right (by unfold v at t;linarith : b-x+F≤x-a+B)]
    unfold tent;ring)
  rw [iv_add hf a u b,iv_add hf u v b,g,w,z]
  unfold u v L rect16 tent
  rw [abs_of_nonneg o]
  ring

theorem rect_swap16 (L W A B C F : ℝ) :
    rect16 L W B A F C=rect16 L W A B C F := by
  unfold rect16
  rw [show B-A-F+C= -(A-B-C+F) by ring,abs_neg]
  ring

theorem Net.cross16 (n : Net m) (g : Empty16 m a b) (f : Empty16 m c d)
    (o : a≤b) (p : c≤d) (t : d-c≤1) (k : b≤c ∨ d≤a) :
    tile m a b c d=rect16 (b-a) (d-c) (m a c) (m a d) (m b c) (m b d) := by
  have u (z : ℝ) : m a z-m b z≤b-a := by linarith only [n.ps.tri a b z,n.asc o]
  have v (z : ℝ) : m b z-m a z≤b-a := by linarith only [n.ps.tri b a z,n.desc o]
  have q : out16 a b c:=k.symm.imp (fun h=>p.trans h) id
  have r : out16 a b d:=k.symm.imp id (fun h=>h.trans p)
  have e (x : ℝ) (i : a≤x) (j : x≤b) :
      panel m c d x=tent (d-c) (min (x-a+m a c) (b-x+m b c))
        (min (x-a+m a d) (b-x+m b d)) := by
    rw [n.row16 f p (k.imp (fun h=>j.trans h) (fun h=>h.trans i)),n.ps.sym c x,
      n.ps.sym d x,n.exit16 g i j q,n.exit16 g i j r]
  rcases le_total 0 (m a c-m a d-m b c+m b d) with z|z
  · exact half16 (n.panel_cont p t) _ _ _ _ _ (u c) (v c) (u d) (v d) z e
  rw [← rect_swap16]
  apply half16 (n.panel_cont p t) _ _ _ _ _ (u d) (v d) (u c) (v c) (by linarith)
  intro x i j
  rw [e x i j]
  unfold tent;ring
#print axioms Net.cross16
end
end LimitPath
