import Strips
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace LimitPath
noncomputable section
variable {e f : Edge} {r : ℝ}

theorem lin_bound {a b c s t : ℝ} (h : |a|≤2*r) (g : |b|≤2*r) (k : |c|≤2*r)
    (u : |s|≤1) (v : |t|≤1) : |s*(a+b)+t*c| ≤ 6*r := by
  have m := abs_add_le (s*(a+b)) (t*c)
  rw [abs_mul,abs_mul] at m
  linarith only [m,abs_add_le a b,h,g,k,
    mul_le_of_le_one_left (abs_nonneg (a+b)) u,mul_le_of_le_one_left (abs_nonneg c) v]

theorem approx_row {a b : ℝ} {g : ℝ→ℝ} (w : Window e f r) (h : a≤b) (l : b-a≤1)
    (hg : Continuous g) (p : ∀ x, a≤x → x≤b → |g x|≤6*r)
    (q : ∀ x, a+r≤x → x≤b-r → |row e f x-g x|≤60*r^2) :
    |iv a b (row e f)-iv a b g|≤80*r^2 := by
  have t := w.rn
  have j := trimmed (row_continuous e f) hg h t (by positivity : 0≤10*r)
    (by positivity : 0≤60*r^2)
    (fun x u v=>by linarith only [abs_sub (row e f x) (g x),row_small w x,p x u v]) q
  exact j.trans (by linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg r)])

def mainPair (e f : Edge) :=
  (2*A^2+H^2)*lenG e f+4*A*H*midG e f+2*A*H*(leftG e f+rightG e f)

theorem pair_error (w : Window e f r) : |unit (row e f)-mainPair e f| ≤ 320*r^2 := by
  have h := basic
  obtain ⟨_,_,hl,hm,ha,hb⟩ := w.basic_bounds
  have u : |A|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have v : |H|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have q := row_continuous e f
  have l := approx_row w (by linarith : 0≤A) (by linarith)
    (g:=fun _=>leftC e f) continuous_const (fun _ _ _=>lin_bound ha hm hl v u)
    (fun x _ hx=>rowL w hx)
  have i := approx_row w (by linarith : A≤1/2) (by linarith)
    (g:=fun x=> -lenG e f*x+upC e f) (by fun_prop) (by
      intro x hx hy
      have a := lin_bound ha hm hl u (show |1/2-x|≤1 by rw [abs_le];constructor <;> linarith)
      unfold upC;convert a using 2;ring)
    (fun x hx hy=>rowI w ⟨hx,hy⟩)
  have j := approx_row w (by linarith : 1/2≤B) (by linarith)
    (g:=fun x=>lenG e f*x+downC e f) (by fun_prop) (by
      intro x hx hy
      have a := lin_bound hb hm hl u (show |x-1/2|≤1 by rw [abs_le];constructor <;> linarith)
      unfold downC;convert a using 2;ring)
    (fun x hx hy=>rowJ w ⟨hx,hy⟩)
  have k := approx_row w (by linarith : B≤1) (by linarith)
    (g:=fun _=>rightC e f) continuous_const (fun _ _ _=>lin_bound hb hm hl v u)
    (fun x hx _=>rowP w hx)
  rw [iv_const] at l k
  rw [affine_iv] at i j
  change |iv 0 1 _-_| ≤ _
  rw [iv_add q 0 B,iv_add q 0 (1/2),iv_add q 0 A]
  unfold mainPair
  simp only [leftC,rightC,upC,downC,abs_le,AB.1,AB.2] at l i j k ⊢
  constructor <;> linarith only [l,i,j,k]
#print axioms pair_error
end
end LimitPath
