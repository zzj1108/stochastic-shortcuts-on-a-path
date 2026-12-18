import Zones
import Trim
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
variable {e f : Edge} {r : ℝ}
theorem two_reg (e f : Edge) : Regular (two e f) :=
  regular (fun b : Bool=>if b then f else e) [true,false] le_rfl

theorem cost_sandwich (e f : Edge) (x y : ℝ) :
    two e f x y ≤ onlyEdge e x y ∧ onlyEdge e x y ≤ two e f x y+delta e f := by
  have t : Pseudo (onlyEdge e) := inserted initial le_rfl _ _
  have h : onlyEdge e f.1 f.2≤0+delta e f := by
    unfold onlyEdge delta
    have g := via base 0 e.1 e.2 f.1 f.2
    unfold base at *
    rw [abs_sub_comm e.1 f.1];linarith only [g]
  exact ⟨keep ..,penalty t (delta_nn _ _) h x y⟩

theorem two_symm (e f : Edge) (x y : ℝ) : two e f x y=two f e x y := by
  have g (a b : Edge) : two a b x y≤two b a x y := by
    have t : Pseudo (onlyEdge a) := inserted initial le_rfl _ _
    have q : Pseudo (two a b) := inserted t le_rfl _ _
    have p : ∀ i j,two a b i j ≤ onlyEdge b i j :=
      largest q (fun i j=>(keep _ _ _ _ i j).trans (keep _ _ _ _ _ _)) (toll t _ _ _)
    exact largest q p ((keep _ _ _ _ _ _).trans (toll initial _ _ _)) _ _
  exact le_antisymm (g e f) (g f e)

theorem Window.basic_bounds (w : Window e f r) :
    |e.1-f.1|≤2*r ∧ |e.2-f.2|≤2*r ∧ |lenG e f|≤2*r ∧ |midG e f|≤2*r ∧
    |leftG e f|≤2*r ∧ |rightG e f|≤2*r := by
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.u.2
  have c := abs_le.mp w.v.1
  have d := abs_le.mp w.v.2
  have m : |e.1-f.1|≤2*r := abs_le.mpr ⟨by linarith,by linarith⟩
  have n : |e.2-f.2|≤2*r := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨m,n,?_,?_,?_,?_⟩
  · unfold lenG dt
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith
  · unfold midG dz
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith
  · unfold leftG
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le (by linarith [w.rn]) (by linarith [under_nn e f])
  · unfold rightG
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le (by linarith [w.rn]) (by linarith [under_nn e f])

theorem Window.control (w : Window e f r) (x y : ℝ) : |save e f x y| ≤ 4*r := by
  have a := cost_sandwich e f x y
  have b := cost_sandwich f e x y
  rw [two_symm f e,delta_sym f e] at b
  have c : delta e f≤4*r := by
    unfold delta;linarith only [w.basic_bounds.1,w.basic_bounds.2.1]
  unfold save
  rw [abs_le]
  constructor <;> linarith [w.rn]

theorem save_cont (e f : Edge) (x : ℝ) : Continuous (save e f x) :=
  ((((edge_reg e).row x).cont.add ((edge_reg f).row x).cont).div_const 2).sub ((two_reg e f).row x).cont

theorem unit_mix {a b c : ℝ→ℝ} (h : Continuous a) (g : Continuous b) (t : Continuous c) :
    unit (fun x=>(a x+b x)/2-c x)=(unit a+unit b)/2-unit c := by
  unfold unit
  rw [intervalIntegral.integral_sub (f:=fun x=>(a x+b x)/2)
      (((h.add g).div_const 2).intervalIntegrable _ _) (t.intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_add
      (h.intervalIntegrable _ _) (g.intervalIntegrable _ _)]

def row (e f : Edge) (x : ℝ) := unit (save e f x)

theorem row_eq (e f : Edge) (x : ℝ) :
    row e f x=(unit (onlyEdge e x)+unit (onlyEdge f x))/2-unit (two e f x) :=
  unit_mix ((edge_reg e).row x).cont ((edge_reg f).row x).cont ((two_reg e f).row x).cont

theorem row_continuous (e f : Edge) : Continuous (row e f) := by
  rw [show row e f=_ from funext (row_eq e f)]
  exact ((((edge_reg e).rows.cont.add (edge_reg f).rows.cont).div_const 2).sub
    (two_reg e f).rows.cont)

theorem saving (e f : Edge) : unit (row e f)=(single e+single f)/2-area (two e f) := by
  rw [show row e f=_ from funext (row_eq e f)]
  exact unit_mix (edge_reg e).rows.cont (edge_reg f).rows.cont (two_reg e f).rows.cont

theorem row_small (w : Window e f r) (x : ℝ) : |row e f x|≤4*r := by
  have t := iv_abs (by norm_num : (0:ℝ)≤1) (save_cont e f x) (fun y _ _=>w.control x y)
  simpa only [sub_zero,one_mul] using t
end
end LimitPath
