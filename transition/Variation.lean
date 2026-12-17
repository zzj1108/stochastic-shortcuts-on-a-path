import Bands12
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace LimitPath
noncomputable section
variable {e f g j : Edge} {r d : ℝ}

theorem slide_outer {a b : ℝ} {F : ℝ→ℝ} (w : Slide e f g j r d) (h : a≤b) (l : b-a≤1)
    (hg : Continuous F) (p : ∀ x, a≤x → x≤b → |F x|≤12*d)
    (q : ∀ x, a+r≤x → x≤b-r → |diffRow e f g j x-F x|≤80*r*d) :
    |iv a b (diffRow e f g j)-iv a b F|≤112*r*d := by
  have t := w.w.rn
  have l1 := w.nn
  have j := trimmed (diff_regular e f g j) hg h t (by positivity : 0≤16*d)
    (by positivity : 0≤80*r*d)
    (fun x u v=>by linarith only [abs_sub (diffRow e f g j x) (F x),w.rows x,p x u v]) q
  exact j.trans (by linarith only [mul_le_mul_of_nonneg_right l (mul_nonneg t w.nn)])

theorem pair_slide (w : Slide e f g j r d) : |unit (diffRow e f g j)-(mainPair e f-mainPair g j)| ≤ 448*r*d := by
  have h := basic
  obtain ⟨hl,hm,ha,hb⟩ := w.constants
  have u : |A|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have v : |H|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have lin {a b c v u : ℝ} (x : |a|≤4*d) (y : |b|≤4*d) (z : |c|≤4*d) (w : |v|≤1) (m : |u|≤1) :
      |v*(a+b)+u*c|≤12*d := by
    have h1:=lin_bound (a:=a) (b:=b) (c:=c) (r:=2*d) (by linarith) (by linarith) (by linarith) w m
    linarith only [h1]
  have q := diff_regular e f g j
  have l := slide_outer w (by linarith : 0≤A) (by linarith)
    (F:=fun _=>(leftC e f-leftC g j)) continuous_const (fun _ _ _=>by
      have a:=lin ha hm hl v u
      unfold leftC;convert a using 2;ring)
    (fun x _ hx=>stripL w hx)
  have i := slide_outer w (by linarith : A≤1/2) (by linarith)
    (F:=fun x=> -(lenG e f-lenG g j)*x+(upC e f-upC g j)) (by fun_prop) (by
      intro x hx hy
      have a := lin ha hm hl u (show |1/2-x|≤1 by rw [abs_le];constructor <;> linarith)
      unfold upC;convert a using 2;ring)
    (fun x hx hy=>stripI w ⟨hx,hy⟩)
  have jj := slide_outer w (by linarith : 1/2≤B) (by linarith)
    (F:=fun x=>(lenG e f-lenG g j)*x+(downC e f-downC g j)) (by fun_prop) (by
      intro x hx hy
      have a := lin hb hm hl u (show |x-1/2|≤1 by rw [abs_le];constructor <;> linarith)
      unfold downC;convert a using 2;ring)
    (fun x hx hy=>stripJ w ⟨hx,hy⟩)
  have k := slide_outer w (by linarith : B≤1) (by linarith)
    (F:=fun _=>(rightC e f-rightC g j)) continuous_const (fun _ _ _=>by
      have a:=lin hb hm hl v u
      unfold rightC;convert a using 2;ring)
    (fun x hx _=>stripP w hx)
  rw [iv_const] at l k
  rw [affine_iv] at i jj
  change |iv 0 1 _-_| ≤ _
  rw [iv_add q 0 B,iv_add q 0 (1/2),iv_add q 0 A]
  unfold mainPair
  simp only [leftC,rightC,upC,downC,abs_le,AB.1,AB.2] at l i jj k ⊢
  constructor <;> linarith only [l,i,jj,k]
#print axioms pair_slide
end
end LimitPath
