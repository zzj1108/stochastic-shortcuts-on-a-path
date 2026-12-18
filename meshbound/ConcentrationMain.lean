import ExcessMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LimitPath
noncomputable section
namespace Many38
variable {ι : Type} {p : ι → ℝ} {l : List ι} {a b c : ℝ}
def loadP (p : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i::t => p i+loadP p t
def pairP (p : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i::t => p i*loadP p t+pairP p t
def off (p : ι → ℝ) : List ι → ℝ
  | [] => 1
  | i::t => (1-p i)*off p t
def avgP (p : ι → ℝ) : List ι → (List ι → ℝ) → ℝ
  | [],f=>f []
  | i::t,f=>(1-p i)*avgP p t f+p i*avgP p t (fun s=>f (i::s))
def emptyFlag : List ι → ℝ
  | [] => 1
  | _::_ => 0

theorem signs (h : ∀ i, Prob (p i)) (l : List ι) :
    0≤loadP p l ∧ 0≤pairP p l ∧ 2*pairP p l≤(loadP p l)^2 := by
  induction l with
  | nil=>simp [loadP,pairP]
  | cons i t ih=>
    simp only [loadP,pairP]
    exact ⟨add_nonneg (h i).1 ih.1,add_nonneg (mul_nonneg (h i).1 ih.1) ih.2.1,
      by linarith only [ih.2.2,sq_nonneg (p i)]⟩

theorem collisions (h : ∀ i, Prob (p i)) (l : List ι) :
    (1-loadP p l/3)*pairP p l≤loadP p l-1+off p l := by
  induction l with
  | nil=>simp [loadP,pairP,off]
  | cons i t ih=>
    obtain ⟨a,b,c⟩:=signs h t
    simp only [loadP,pairP,off]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h i).2),
      mul_le_mul_of_nonneg_left c (h i).1,mul_nonneg (sq_nonneg (p i)) a,
      mul_nonneg (mul_nonneg (h i).1 a) b]

theorem affine (h : ∀ i, Prob (p i)) (l : List ι) {f : List ι → ℝ}
    (low : ∀ t : List ι, a+t.length*b+emptyFlag t*c ≤ f t) :
    a+loadP p l*b+off p l*c≤avgP p l f := by
  induction l generalizing a c f with
  | nil=>simpa [avgP,loadP,off,emptyFlag] using low []
  | cons i t ih=>
    have cl:=ih low
    have op:=ih (a:=a+b) (c:=0) (f:=fun s=>f (i::s)) (by
      intro s
      have g:=low (i::s)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,emptyFlag] at g
      linarith only [g])
    simp only [avgP,off,loadP]
    linarith only [mul_le_mul_of_nonneg_left cl (sub_nonneg.mpr (h i).2),
      mul_le_mul_of_nonneg_left op (h i).1]

theorem penalized (h : ∀ i, Prob (p i)) (s : loadP p l≤1) {f : List ι → ℝ}
    (hc : 0≤c)
    (low : ∀ t : List ι, a-c+t.length*(b-a+c)+emptyFlag t*c ≤ f t) :
    (1-loadP p l)*a+loadP p l*b+pairP p l*(2*c/3)≤avgP p l f := by
  have m:=mul_le_mul_of_nonneg_right s (signs h l).2.1
  have k : 2/3*pairP p l≤loadP p l-1+off p l:=by linarith only [m,collisions h l]
  linarith only [affine h l low,mul_le_mul_of_nonneg_right k hc]

theorem closed (h : ∀ i, Prob (p i)) (hs : loadP p l=0) (f : List ι → ℝ) :
    avgP p l f=f [] := by
  induction l with
  | nil=>rfl
  | cons i t ih=>
    rw [loadP] at hs
    have z : p i=0:=by linarith only [hs,(h i).1,(signs h t).1]
    simp [avgP,z,ih (by linarith)]

theorem sparse (h : ∀ i, Prob (p i)) (hs : pairP p l=0) {f : List ι → ℝ}
    (one : ∀ i, 0<p i → f [i]=b) :
    avgP p l f=(1-loadP p l)*f []+loadP p l*b := by
  induction l with
  | nil=>simp [avgP,loadP]
  | cons i t ih=>
    rw [pairP] at hs
    obtain ⟨a,e,_⟩:=signs h t
    have z : pairP p t=0:=by linarith only [hs,e,mul_nonneg (h i).1 a]
    rw [avgP,loadP,ih z]
    rcases (h i).1.eq_or_lt with v|v
    · rw [←v];ring
    · have w : loadP p t=0:=by
        apply (mul_eq_zero.mp (show p i*loadP p t=0 by linarith only [z,hs])).resolve_left v.ne'
      rw [closed h w,one i v,w]
      ring

variable {k : ℕ} {u : Layout k}
def state (u : Layout k) (t : List (Fin k)) := area (metric u 0 t)
theorem pos (u : Layout k) (t : List (Fin k)) : 0≤state u t := by
  unfold state area unit
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  apply intervalIntegral.integral_nonneg (by norm_num)
  exact fun y _=>(good u t le_rfl).pos x y

theorem by_count (v : u∈box k) (t : List (Fin k)) :
    1/3-1/30+t.length*(single anchor-1/3+1/30)+emptyFlag t*(1/30) ≤ state u t := by
  match t with
  | [] =>
    change (1:ℝ)/3-1/30+(0:ℕ)*(single anchor-1/3+1/30)+1*(1/30)≤area base
    rw [straight_area];norm_num
  | [i] =>
    simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,emptyFlag]
    have z : single anchor≤state u [i]:=anchor_min (valid_of_mem v i)
    linarith only [z]
  | [i,j] =>
    simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,emptyFlag]
    have z : low17≤state u [i,j]:=pair17 (valid_of_mem v j) (valid_of_mem v i)
    linarith only [z,low_num17,Budget35.anchor_cap]
  | i::j::a::l =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,emptyFlag]
    have z : single anchor-1/3+1/30≤0:=by linarith only [Budget35.anchor_cap]
    linarith only [pos u (i::j::a::l),Budget35.anchor_cap,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) l.length) z]

theorem concentration {p : Fin k → ℝ} {l : List (Fin k)} (v : u∈box k)
    (h : ∀ i, Prob (p i)) (s : loadP p l≤1) :
    Budget35.floorCost (loadP p l)+pairP p l/45≤avgP p l (state u) := by
  unfold Budget35.floorCost
  linarith only [penalized h s (by norm_num : (0:ℝ)≤1/30) (by_count v)]

theorem attainment {p : Fin k → ℝ} {l : List (Fin k)}
    (h : ∀ i, Prob (p i)) (s : loadP p l≤1) :
    (∃ u : Layout k, u∈box k ∧ avgP p l (state u)=Budget35.floorCost (loadP p l)) ↔
      pairP p l=0 := by
  constructor
  · rintro ⟨u,v,e⟩
    linarith only [e,concentration v h s,(signs h l).2.1]
  · intro e
    let u : Layout k:=fun _=>anchor
    refine ⟨u,mem_of_valid (fun _=>anchor_valid),?_⟩
    rw [sparse h e (b:=single anchor) (fun _ _=>rfl),show state u []=1/3 from straight_area]
    unfold Budget35.floorCost;ring

#print axioms collisions
#print axioms penalized
#print axioms sparse
#print axioms by_count
#print axioms concentration
#print axioms attainment
end Many38
end
end LimitPath
