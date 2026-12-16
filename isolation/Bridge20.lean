import SpreadMain
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {n : ℕ} {v z : Plan n 3} {a b c x y z' : ℝ}

def one20 (v : Plan n 3) := discreteState v [0]+discreteState v [1]+discreteState v [2]
def two20 (v : Plan n 3) := discreteState v [0,1]+discreteState v [0,2]+discreteState v [1,2]
def all20 (v : Plan n 3) := discreteState v [0,1,2]
def arch20 (v z : Plan n 3) :=
 (two20 v-two20 z)-(one20 v-one20 z)-(all20 v-all20 z)

theorem poly20 (v z : Plan n 3) (t : ℝ) :
 value v t-value z t =
 t*curve (one20 v-one20 z) (two20 v-two20 z) (all20 v-all20 z) t := by
 rw [value,value,show List.finRange 3=[0,1,2] from rfl]
 simp only [mean,curve,one20,two20,all20,discreteState,metric]
 ring

theorem arch_cost20 (v z : Plan n 3) (hn : 0<n) :
 arch20 v z≤bend (draw v) (draw z)+26*(1/(n:ℝ)) := by
 have h (u w : Plan n 3) (l : Labels) :
   discreteState u l-discreteState w l ≤ score (draw u) l-score (draw w) l+
    (2+(l.length:ℝ))*(1/(n:ℝ)) := by
   change _ ≤ continuousState u l-continuousState w l+_
   linarith only [(toll_bounds u l hn).2,(toll_bounds w l hn).1]
 have j (i : Fin 3) : discreteState z [i]-discreteState v [i] ≤
   single (draw z i)-single (draw v i)+3*(1/(n:ℝ)) := by
   have f:=h z v [i]
   norm_num only [List.length_singleton,Nat.cast_one,show (2:ℝ)+1=3 by norm_num] at f
   exact f
 have k (i j : Fin 3) := h v z [i,j]
 have m:=h z v [0,1,2]
 norm_num at k m
 unfold arch20 bend one20 two20 all20 S T U
 simp only [one_div] at j ⊢
 linarith only [j 0,j 1,j 2,k 0 1,k 0 2,k 1 2,m]

theorem travel_cost20 {u w : Trio} (hu : u∈box 3) (hw : w∈box 3) :
 motion u w ≤ 6 := by
 have s (i : Fin 3) : shift u w i ≤ 2 := by
   have a:=valid_of_mem hu i
   have b:=valid_of_mem hw i
   unfold shift
   unfold valid at a b
   cases abs_cases ((w i).1-(u i).1) <;> cases abs_cases ((u i).2-(w i).2) <;> linarith
 unfold motion
 rw [show List.finRange 3=[0,1,2] from rfl]
 simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 linarith only [s 0,s 1,s 2]

theorem arch_cap20 (hn : 5≤n) (hv : Legal v) (hz : Legal z) : arch20 v z ≤ 30 := by
 have b : 1/(n:ℝ)≤1/5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
 linarith only [b,arch_cost20 v z (by omega),bend_bound (draw v) (draw z),
   travel_cost20 (drawn hv) (drawn hz)]

/-- A competitor winning strictly inside has small losses at both ends. -/
theorem shoulders20 (h : a<b) (i : b<c) (l : curve x y z' a ≤ 0)
 (m : 0<curve x y z' b) (r : curve x y z' c ≤ 0) :
  0<y-x-z' ∧ -(c-a)^2*(y-x-z') ≤ curve x y z' a ∧
             -(c-a)^2*(y-x-z') ≤ curve x y z' c := by
 have pos : 0<y-x-z' := pos_of_mul_pos_right (m.trans_le (interpolation h i l r))
   (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr i.le))
 have k:=sub_pos.mpr (h.trans i)
 have f:=mul_pos k m
 have L:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) r
 have R:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr i.le) l
 unfold curve at f L R ⊢
 refine ⟨pos,?_,?_⟩
 · apply le_of_mul_le_mul_left _ (sub_pos.mpr i)
   have t:=mul_nonneg (mul_nonneg k.le (sq_nonneg (c-b))) pos.le
   linarith only [f,L,t]
 · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
   have t:=mul_nonneg (mul_nonneg k.le (sq_nonneg (b-a))) pos.le
   linarith only [f,R,t]

#print axioms poly20
#print axioms arch_cost20
#print axioms shoulders20
end
end LimitPath
