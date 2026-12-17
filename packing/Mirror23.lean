import Support23
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

/-- Coordinate reflection of a layout about another layout. -/
def opposite23 (u v : Trio) : Trio := fun i=>(2*(u i).1-(v i).1,2*(u i).2-(v i).2)

theorem cost_flip23 (e : area base=1/3) (h : valid (a,x)) :
    single (a,x)=J23 (1-x) (1-a) := by
  rw [single17 e h]
  unfold J23 tails17 gap17
  ring

theorem inside23 (e : area base=1/3) (h : valid (a,x)) (j : single (a,x)≤21623/10^5) :
    1/50≤a ∧ 3/10≤x-a ∧ x≤49/50 := by
  obtain ⟨l,m,n⟩:=(show 0≤a ∧ a≤x ∧ x≤1 from h)
  have s:=free23 l m n ((single17 e h).symm.le.trans j)
  have k:=free23 (a:=1-x) (x:=1-a) (by linarith) (by linarith) (by linarith)
    ((cost_flip23 e h).symm.le.trans j)
  exact ⟨by linarith only [k.2],s⟩

theorem close23 (d : dist v u≤r) (i : Fin 3) :
    |(v i).1-(u i).1|≤r ∧ |(v i).2-(u i).2|≤r := by
  have b:=(dist_le_pi_dist v u i).trans d
  rwa [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at b

theorem opposite_box23 (e : area base=1/3) (h : u∈box 3) (f : S u≤60675/10^5)
    (d : dist v u≤r) (g : r≤1/50) : opposite23 u v∈box 3 ∧ dist (opposite23 u v) u≤r := by
  constructor
  · apply mem_of_valid
    intro i
    obtain ⟨l,m,n⟩:=inside23 e (a:=(u i).1) (x:=(u i).2) (valid_of_mem h i)
      (by linarith only [f,one_s17 e h i])
    have t:=abs_le.mp (close23 d i).1
    have w:=abs_le.mp (close23 d i).2
    simp only [opposite23,valid]
    exact ⟨by linarith,by linarith,by linarith⟩
  · apply (dist_pi_le_iff (dist_nonneg.trans d)).mpr
    intro i
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    simp only [opposite23,show ∀ x y : ℝ,2*x-y-x= -(y-x) from fun _ _=>by ring,abs_neg]
    exact close23 d i

theorem cubic23 (l : 0≤x) (d : |y-x|≤r) :
    tails17 y+tails17 (2*x-y)≤2*tails17 x+2*r^2 ∧
    gap17 y+gap17 (2*x-y)≤2*gap17 x+r^2 := by
  have t:=mul_nonneg (sub_nonneg.mpr (abs_le.mp d).2)
    (show 0≤r+(y-x) by linarith only [(abs_le.mp d).1])
  unfold tails17 gap17
  constructor <;> linarith only [t,mul_nonneg l (sq_nonneg (y-x))]

theorem midpoint23 (e : area base=1/3) (h : valid (a,x)) (g : valid (b,y))
    (w : valid (2*a-b,2*x-y)) (d : |b-a|≤r) (k : |y-x|≤r) :
    single (b,y)+single (2*a-b,2*x-y)≤2*single (a,x)+8*r^2 := by
  have s:=(cubic23 (show 0≤a from h.1) d).1
  have t:=(cubic23 (show 0≤1-x from sub_nonneg.mpr h.2.2)
    (show |(1-y)-(1-x)|≤r by rw [show 1-y-(1-x)= -(y-x) by ring,abs_neg];exact k)).1
  have z:=(cubic23 (show 0≤x-a from sub_nonneg.mpr h.2.1)
    (show |(y-b)-(x-a)|≤2*r by
      rw [abs_le];constructor <;> linarith only [abs_le.mp d,abs_le.mp k])).2
  rw [single17 e g,single17 e w,single17 e h,
    show 1-(2*x-y)=2*(1-x)-(1-y) by ring,show 2*x-y-(2*a-b)=2*(x-a)-(y-b) by ring]
  linarith only [s,t,z]

theorem S_mid23 (e : area base=1/3) (h : u∈box 3) (g : v∈box 3)
    (w : opposite23 u v∈box 3) (d : dist v u≤r) :
    S v+S (opposite23 u v)≤2*S u+24*r^2 := by
  have z (i : Fin 3) : single (v i)+single (opposite23 u v i)≤2*single (u i)+8*r^2 :=
    midpoint23 e (a:=(u i).1) (x:=(u i).2) (b:=(v i).1) (y:=(v i).2)
      (valid_of_mem h i) (valid_of_mem g i) (valid_of_mem w i) (close23 d i).1 (close23 d i).2
  unfold S
  linarith only [z 0,z 1,z 2]

theorem motion23 (d : dist v u≤r) : T v≤T u+12*r ∧ U v≤U u+6*r := by
  have z (i j : Fin 3) : score v [i,j]≤score u [i,j]+4*r := by
    have k:=state_move v u [i,j]
    change score v [i,j]≤score u [i,j]+((2:ℕ):ℝ)*(2*dist v u) at k
    norm_num only [Nat.cast_ofNat] at k
    linarith only [k,d]
  constructor
  · unfold T
    linarith only [z 0 1,z 0 2,z 1 2]
  · have k:=state_move v u [0,1,2]
    change U v≤U u+((3:ℕ):ℝ)*(2*dist v u) at k
    norm_num only [Nat.cast_ofNat] at k
    linarith only [k,d]

theorem E_mid23 (e : area base=1/3) (h : u∈box 3) (g : v∈box 3)
    (hp : 0<p) (hq : p≤1) (s : S u≤60675/10^5) (d : dist v u≤p/100000) :
    opposite23 u v∈box 3 ∧
    energy v p+energy (opposite23 u v) p≤2*energy u p+p^3/4000 := by
  obtain ⟨w,z⟩:=opposite_box23 e h s d (by linarith)
  have a0:=S_mid23 e h g w d
  obtain ⟨a1,a2⟩:=motion23 d
  obtain ⟨b1,b2⟩:=motion23 z
  have l:=sub_nonneg.mpr hq
  refine ⟨w,?_⟩
  linarith only [expansion v p, expansion (opposite23 u v) p, expansion u p,
    mul_le_mul_of_nonneg_left a0 (show 0≤p*(1-p)^2 by positivity),
    mul_le_mul_of_nonneg_left (add_le_add a1 b1) (show 0≤p^2*(1-p) by positivity),
    mul_le_mul_of_nonneg_left (add_le_add a2 b2) (show 0≤p^3 by positivity),
    mul_nonneg (pow_nonneg hp.le 4) l,pow_nonneg hp.le 4,pow_nonneg hp.le 3]

#print axioms opposite_box23
#print axioms S_mid23
#print axioms E_mid23
end
end LimitPath
