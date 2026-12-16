import Numbers20
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {n : ℕ} {a b c m x y z : ℝ}

def lattice20 (n : ℕ) (v : ℝ) := ∃ j : ℤ, (n:ℝ)^3*v=(j:ℝ)
theorem lattice20.plus (f : lattice20 n x) (g : lattice20 n y) : lattice20 n (x+y) := by
 obtain ⟨i,h⟩:=f
 obtain ⟨j,k⟩:=g
 exact ⟨i+j,by rw [mul_add,h,k,Int.cast_add]⟩
theorem lattice20.minus (f : lattice20 n x) (g : lattice20 n y) : lattice20 n (x-y) := by
 obtain ⟨i,h⟩:=f
 obtain ⟨j,k⟩:=g
 exact ⟨i-j,by rw [mul_sub,h,k,Int.cast_sub]⟩
theorem integral20 (hn : 0<n) (v : Plan n 3) (s : Labels) :
 lattice20 n (discreteState v s) := by
 refine ⟨∑ i : Fin n, ∑ j : Fin n, (hops v s i j:ℤ),?_⟩
 unfold discreteState
 rw [ordered_sum,mul_div_cancel₀ _ (by positivity : (n:ℝ)^3≠0)]
 push_cast
 rfl

theorem lattice20.discriminant (X : lattice20 n x) (Y : lattice20 n y) (Z : lattice20 n z)
 (q : 0<y^2-4*x*z) (hn : 0<n) :
 1 ≤ (n:ℝ)^6*(y^2-4*x*z) := by
 obtain ⟨i,h⟩:=X
 obtain ⟨j,k⟩:=Y
 obtain ⟨l,g⟩:=Z
 have d : (n:ℝ)^6*(y^2-4*x*z)=((j^2-4*i*l : ℤ):ℝ) := by
   push_cast
   rw [← h,← k,← g]
   ring
 rw [d]
 have p : 0<((j^2-4*i*l : ℤ):ℝ) := d ▸ (show (0:ℝ)<(n:ℝ)^6*(y^2-4*x*z) by positivity)
 have p' : (0:ℤ)<j^2-4*i*l := by exact_mod_cast p
 exact_mod_cast (show (1:ℤ)≤j^2-4*i*l by omega)

/-- The vertex lies between the shoulders. The discriminant is squeezed by both. -/
theorem disc20 (f : a<b) (g : b<c) (p : 0<y-x-z)
 (A : curve x y z a≤0) (B : 0<curve x y z b) (C : curve x y z c≤0) :
 0<y^2-4*x*z ∧ y^2-4*x*z ≤ (y-x-z)^2*(c-a)^2 := by
 let M:=y-x-z
 let D:=fun t : ℝ=>y-2*x-2*M*t
 have id (t : ℝ) : y^2-4*x*z = D t ^2+4*M*curve x y z t := by
   unfold D M curve
   ring
 have L : 0<D a := by
   apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr f.le)
   have v:=mul_nonneg p.le (sq_nonneg (b-a))
   unfold D M
   unfold curve at A B
   linarith only [A,B,v]
 have R : D c<0 := by
   apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr g.le)
   have v:=mul_nonneg p.le (sq_nonneg (c-b))
   unfold D M
   unfold curve at B C
   linarith only [B,C,v]
 have sum : D a-D c=2*M*(c-a) := by unfold D; ring
 have pm : 0<M:=p
 constructor
 · linarith only [id b,sq_nonneg (D b),mul_pos pm B]
 · change _≤M^2*(c-a)^2
   rcases le_total (D a) (-D c) with h|h
   · have v : D a ≤ M*(c-a) := by linarith only [h,sum]
     linarith only [id a,mul_nonpos_of_nonneg_of_nonpos pm.le A,pow_le_pow_left₀ L.le v 2]
   · have v : -D c ≤ M*(c-a) := by linarith only [h,sum]
     linarith only [id c,mul_nonpos_of_nonneg_of_nonpos pm.le C,pow_le_pow_left₀ (neg_nonneg.mpr R.le) v 2]

theorem width_floor20 {v w : Plan n 3} (hn : 0<n) (h : 0<a) (f : a<b) (g : b<c)
 (A : Near v a 0) (C : Near v c 0) (W : Legal w) (B : value w b < value v b)
 (t : arch20 v w*Real.sqrt n ≤ 1800000000) :
 1 ≤ (1800000000:ℝ)^2*(n:ℝ)^5*(c-a)^2 := by
 have O (u : Plan n 3) : lattice20 n (one20 u) :=
    ((integral20 hn u [0]).plus (integral20 hn u [1])).plus (integral20 hn u [2])
 have T (u : Plan n 3) : lattice20 n (two20 u) :=
    ((integral20 hn u [0,1]).plus (integral20 hn u [0,2])).plus (integral20 hn u [1,2])
 let F:=curve (one20 v-one20 w) (two20 v-two20 w) (all20 v-all20 w)
 have hit (r : ℝ) (l : 0<r) (s : Near v r 0) : F r≤0 := by
   apply le_of_mul_le_mul_left _ l
   unfold F
   rw [← poly20,mul_zero]
   linarith only [s.2 w W]
 have mid : 0<F b := by
   apply lt_of_mul_lt_mul_left _ (h.trans f).le
   unfold F
   rw [← poly20,mul_zero]
   exact sub_pos.mpr B
 have P:=(peak20 h f g A C W B).1
 have D:=disc20 f g P (hit a h A) mid (hit c ((h.trans f).trans g) C)
 have S : lattice20 n (all20 v-all20 w):=(integral20 hn v [0,1,2]).minus (integral20 hn w [0,1,2])
 have Z:=lattice20.discriminant ((O v).minus (O w)) ((T v).minus (T w)) S D.1 hn
 have V:=pow_le_pow_left₀ (mul_nonneg P.le (Real.sqrt_nonneg n)) t 2
 rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at V
 refine Z.trans ((mul_le_mul_of_nonneg_left D.2 (by positivity : (0:ℝ)≤(n:ℝ)^6)).trans ?_)
 unfold arch20 at V
 linarith only [mul_le_mul_of_nonneg_right V (show (0:ℝ)≤(n:ℝ)^5*(c-a)^2 by positivity)]

#print axioms disc20
#print axioms width_floor20
end
end LimitPath
