import Rigidity20
import Lattice20
set_option autoImplicit false
set_option maxHeartbeats 22000000
namespace LimitPath
noncomputable section
variable {n : ℕ} {v w : Plan n 3} {p r e a b c : ℝ}

/-- For band anchors use a rounded optimal braid, avoiding arbitrary endpoint collisions. -/
theorem anchored20 (hn : 100≤n) (hp : prob16 p) (h : Near v p (p*e)) :
 Near20 (draw v) p (12/(n:ℝ)+e) := by
 obtain ⟨i,j,k,l,g,o⟩:=representative20 hp
 obtain ⟨z,f,d⟩:=rounded15 (a:=i) (b:=j) (c:=k) (d:=l) hn
    (by simp only [region19,near19,abs_le] at g;linarith)
    (by simp only [region19,near19,abs_le] at g;linarith)
    (by simp only [region19,near19,abs_le] at g;linarith)
    (by simp only [region19,near19,abs_le] at g;linarith)
    (by simp only [region19,near19,abs_le] at g;linarith)
 have t:=relative_grid v z (by omega) (prob20 hp)
 have s:=move (draw z) (braid i j k l) (prob20 hp)
 have u:=mul_le_mul_of_nonneg_left d (prob20 hp).1
 norm_num only [Nat.cast_ofNat] at t s
 have eq : 3*3*p/(n:ℝ)+6*(p*((1/2:ℝ)/n))=p*(12/(n:ℝ)) := by ring
 refine ⟨drawn h.1,fun y hy=>?_⟩
 linarith only [t,s,u,h.2 z f,o.2 y hy,eq]

theorem anchor_zero20 (hn : 100≤n) (hp : prob16 p) (h : Near v p 0) :
 Near20 (draw v) p (12/(n:ℝ)) := by
 simpa only [add_zero] using anchored20 (e:=0) hn hp (by simpa only [mul_zero] using h : Near v p (p*0))

theorem free_grid20 (hn : 5≤n) (hr : Prob r) (g : Near v r (r*e)) :
 Near20 (draw v) r (45/(n:ℝ)+e) := by
 refine ⟨drawn g.1,fun u hu=>?_⟩
 have m:=scaled_transfer (r:=2) (by norm_num : 3≤2*2) hn hr g hu
 norm_num only [Nat.cast_ofNat] at m
 rw [show 3*r*15/(n:ℝ) = r*(45/n) by ring] at m
 linarith only [m]

theorem finite_loss20 (hn : 60000000≤n) (hp : prob16 p) (hr : Prob r) (l : 0<r)
 (h : Near v p 0) (g : Near v r (r*e)) :
 (r-p)^2/400 ≤ 4857/(n:ℝ)+e := by
 have q : (60000000:ℝ)≤n:=by exact_mod_cast hn
 have k : 12/(n:ℝ)≤1/5000000 := by
   rw [div_le_iff₀ (show (0:ℝ)<n by linarith)]
   linarith only [q]
 have m:=robust20 hp hr l (anchor_zero20 (by omega) hp h) k (free_grid20 (by omega) hr g)
 rwa [show 401*(12/(n:ℝ))+(45/n+e)=4857/n+e by ring] at m

theorem width20 (hn : 5≤n) (hp : prob16 p) (hr : Prob r) (l : 0<r)
 (h : Near v p 0) (g : Near v r 0) :
 (n:ℝ)*(r-p)^2 ≤ 35000000 ∧ (60000000≤n → (n:ℝ)*(r-p)^2 ≤ 1942800) := by
 have u : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
 have cap (b : 60000000≤n) : (n:ℝ)*(r-p)^2 ≤ 1942800 := by
   have f:=(finite_loss20 (e:=0) b hp hr l h (by simpa only [mul_zero] using g : Near v r (r*0)))
   rw [add_zero] at f
   apply width_num20 u
   rwa [show 401*(12/(n:ℝ))+45/n=4857/n by ring]
 refine ⟨?_,cap⟩
 by_cases k : 60000000≤n
 · linarith only [cap k]
 have z : (n:ℝ)≤60000000:=by exact_mod_cast (show n≤60000000 by omega)
 have y : (r-p)^2 ≤ (19/25:ℝ)^2 := by
   rw [← sq_abs (r-p)]
   apply pow_le_pow_left₀ (abs_nonneg _)
   rw [abs_le]
   constructor <;> linarith only [hp.1,hp.2,hr.1,hr.2,l]
 linarith only [mul_le_mul_of_nonneg_left y u.le,z]

theorem anchor_arch20 (hn : 5≤n) (hp : prob16 p)
 (h : Near v p 0) (wok : Legal w) (s : (n:ℝ)*(c-a)^2≤35000000)
 (k : value w p ≤ value v p+p*((c-a)^2*arch20 v w)) :
 arch20 v w*Real.sqrt n ≤ 1800000000 := by
 have N : (5:ℝ)≤n:=by exact_mod_cast hn
 have m:=arch_cap20 hn h.1 wok
 by_cases big : 100≤n
 · have hw : Near w p (p*((c-a)^2*arch20 v w)) := by
     refine ⟨wok,fun z hz=>?_⟩
     linarith only [k,h.2 z hz]
   obtain ⟨i,j,k',l,t⟩:=representative20 hp
   obtain ⟨g,u,x,y⟩:=radii20 N s m
   have A:=curvature20 hp t (anchor_zero20 big hp h) x g
   have B:=curvature20 hp t (anchored20 big hp hw) y u
   apply decay20 N
   have f:=arch_cost20 v w (by omega)
   rw [abs_le] at A B
   unfold bend at A B f
   linarith only [A,B,f]
 · have Y : (n:ℝ)<100:=by exact_mod_cast (show n<100 by omega)
   have X : Real.sqrt n ≤ 10:=by
     nlinarith only [Y,Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg n]
   linarith only [mul_le_mul_of_nonneg_right m (Real.sqrt_nonneg n),X]

/-- One of the two outer probabilities is in the band. The middle may be anywhere between them. -/
theorem window20 (hn : 5≤n) (ha : 0<a) (i : a<b) (j : b<c) (hc : c≤1)
 (band : prob16 a ∨ prob16 c) (h : Near v a 0) (g : Near v c 0)
 (hw : Legal w) (win : value w b < value v b) :
 (n:ℝ)*(c-a)^2 ≤ 35000000 ∧ (60000000≤n → (n:ℝ)*(c-a)^2 ≤ 1942800) ∧
 1 ≤ (1800000000:ℝ)^2*(n:ℝ)^5*(c-a)^2 ∧
 (value v b-value w b)*Real.sqrt n ≤ 1800000000*b*(b-a)*(c-b) ∧
 (value v b-value w b)*Real.sqrt n*n ≤ 15750000000000000 := by
 have L:=ha.trans (i.trans j)
 have P : (n:ℝ)*(c-a)^2≤35000000 ∧ (60000000≤n → (n:ℝ)*(c-a)^2≤1942800) := by
   rcases band with z|z
   · exact width20 hn z ⟨L.le,hc⟩ L h g
   · rw [show (c-a)^2=(a-c)^2 by ring]
     exact width20 hn z ⟨ha.le,(i.trans j).le.trans hc⟩ ha g h
 obtain ⟨_,d,x,y⟩:=peak20 ha i j h g hw win
 have M : arch20 v w*Real.sqrt n ≤ 1800000000 := by
   rcases band with z|z
   · exact anchor_arch20 hn z h hw P.1 x
   · exact anchor_arch20 hn z g hw P.1 y
 exact ⟨P.1,P.2,width_floor20 (by omega) ha i j h g hw win M,
   cubic_hit20 (by exact_mod_cast hn) ha i j hc P.1 d M⟩

#print axioms anchored20
#print axioms finite_loss20
#print axioms width20
#print axioms anchor_arch20
#print axioms window20
end
end LimitPath
