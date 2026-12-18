import MeshMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
namespace Joint42
open Many38 Coupling39
variable {ι : Type} {p : ι → ℝ} {k : ℕ} {u : Layout k}
def total (w : ι → ℝ) : List ι → ℝ
  | []=>0
  | i::t=>w i+total w t
theorem avg_affine (p w : ι → ℝ) (l : List ι) (a b : ℝ) :
    avgP p l (fun t=>a+total w t+emptyFlag t*b)=
      a+total (fun i=>p i*w i) l+off p l*b := by
  induction l generalizing a b with
  | nil=>simp [avgP,total,emptyFlag,off]
  | cons i t ih=>
    rw [avgP,ih,off,total]
    have e : (fun s=>a+total w (i::s)+emptyFlag (i::s)*b)=
        (fun s=>a+w i+total w s+emptyFlag s*0):=by funext s;simp [total,emptyFlag,add_assoc]
    rw [e,ih];ring

theorem mono (h : ∀ i,Prob (p i)) (l : List ι) {f g : List ι→ℝ} (m : ∀ t,f t≤g t) :
    avgP p l f≤avgP p l g:=by
  induction l generalizing f g with
  | nil=>exact m []
  | cons i t ih=>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih m) (sub_nonneg.mpr (h i).2))
      (mul_le_mul_of_nonneg_left (ih (f:=fun s=>f (i::s)) (g:=fun s=>g (i::s)) (fun s=>m (i::s))) (h i).1)

def W (u : Layout k) (p : Fin k→ℝ) (t : List (Fin k)) := total (fun i=>p i*(radius (u i))^2) t
def model (u : Layout k) (a b : ℝ) (t : List (Fin k)) :=
  1/3-b+total (fun i=>single anchor-1/3+b+a*(radius (u i))^2) t+emptyFlag t*b
theorem model_cost (u : Layout k) (p : Fin k→ℝ) (a b : ℝ) (l : List (Fin k)) :
    avgP p l (model u a b)=Budget35.floorCost (loadP p l)+a*W u p l+b*(loadP p l-1+off p l):=by
  unfold model
  rw [avg_affine]
  have e : total (fun i=>p i*(single anchor-1/3+b+a*(radius (u i))^2)) l=
      loadP p l*(single anchor-1/3+b)+a*W u p l:=by
    unfold W
    induction l with
    | nil=>simp [total,loadP]
    | cons i l ih=>rw [total,ih,loadP,total];ring
  rw [e,Budget35.floorCost];ring

theorem radius_cap {e : Edge} (v : valid e) : (radius e)^2≤1 ∧ single e-single anchor≤(radius e)^2 := by
  obtain ⟨a,b⟩:=e
  have t:=tau_bounds
  have r:=gap_formula v
  simp only [valid] at v
  have x:=le_max_left |b-a-τ| |a+b-1|
  have y:=le_max_right |b-a-τ| |a+b-1|
  rw [rad_shape]
  have m : max |b-a-τ| |a+b-1|≤1:=by
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith
  constructor
  · nlinarith only [m,(abs_nonneg _).trans x]
  have i:=pow_le_pow_left₀ (abs_nonneg _) x 2
  have j:=pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at i j
  linarith only [r,i,j,mul_nonneg (sq_nonneg (b-a-τ)) (show 0≤b-a+2*τ by linarith),
    mul_nonneg (sq_nonneg (a+b-1)) (show 0≤1-(b-a) by linarith)]

theorem states (v : u∈box k) (l : List (Fin k)) :
    model u (1/120) (1/60) l≤state u l ∧ state u l≤model u 1 (1/3) l:=by
  have up : state u l≤1/3:=by
    have a : Regular base:=regular u [] (le_refl (0:ℝ))
    have f:=area_le (regular u l le_rfl) a (c:=0) (fun x y=>by rw [add_zero];exact direct u 0 l x y)
    unfold state
    linarith only [f,straight_area]
  have s (t : List (Fin k)) (a b : ℝ) :
      model u a b t=line t.length+a*total (fun i=>(radius (u i))^2) t+b*extra t:=by
    have e : total (fun i=>single anchor-1/3+b+a*(radius (u i))^2) t=
        t.length*(single anchor-1/3+b)+a*total (fun i=>(radius (u i))^2) t:=by
      induction t with
      | nil=>simp [total]
      | cons i t ih=>rw [total,ih,total,List.length_cons,Nat.cast_add,Nat.cast_one];ring
    rw [model,e,line,extra];ring
  rw [s,s]
  match l with
  | []=>simp [line,extra,emptyFlag,total,show state u []=1/3 from straight_area]
  | [i]=>
    simp only [line,extra,emptyFlag,total,List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_add,Nat.cast_one,show state u [i]=single (u i) from rfl]
    constructor <;>linarith only [coercive (valid_of_mem v i),(radius_cap (valid_of_mem v i)).2,sq_nonneg (radius (u i))]
  | i::j::t=>
    have m (l : List (Fin k)) : 0≤total (fun i=>(radius (u i))^2) l ∧ total (fun i=>(radius (u i))^2) l≤l.length:=by
      induction l with
      | nil=>simp [total]
      | cons i t ih=>
        rw [total,List.length_cons,Nat.cast_add,Nat.cast_one]
        exact ⟨add_nonneg (sq_nonneg _) ih.1,by linarith only [ih.2,(radius_cap (valid_of_mem v i)).1]⟩
    have f:=gap v (i::j::t)
    have g:=m (i::j::t)
    simp only [line,extra,emptyFlag,List.length_cons,Nat.cast_add,Nat.cast_one] at f g ⊢
    constructor <;>linarith only [f,g.1,g.2,up,Nat.cast_nonneg (α:=ℝ) t.length,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t.length) (show 0≤single anchor by linarith only [one_num17 straight_area anchor_valid]),one_num17 straight_area anchor_valid]

theorem reverse_collision (h : ∀ i,Prob (p i)) (l : List ι) : loadP p l-1+off p l≤pairP p l:=by
  induction l with
  | nil=>simp [loadP,off,pairP]
  | cons i l ih=>
    have z : 0≤loadP p l-1+off p l:=by
      clear ih
      induction l with
      | nil=>simp [off,loadP]
      | cons j t g=>
        rw [off,loadP]
        linarith only [mul_nonneg (sub_nonneg.mpr (h j).2) g,mul_nonneg (h j).1 (Many38.signs h t).1]
    rw [off,loadP,pairP]
    linarith only [ih,mul_nonneg (h i).1 z]

theorem stability {p : Fin k→ℝ} (v : u∈box k) (h : ∀ i,Prob (p i)) (l : List (Fin k))
    (s : loadP p l≤1) :
    W u p l/120+pairP p l/90≤avgP p l (state u)-Budget35.floorCost (loadP p l) ∧
    avgP p l (state u)-Budget35.floorCost (loadP p l)≤W u p l+pairP p l/3:=by
  have f:=mono h l (fun t=>(states v t).1)
  have g:=mono h l (fun t=>(states v t).2)
  rw [model_cost] at f g
  constructor <;>linarith only [f,g,collisions h l,reverse_collision h l,
    mul_le_mul_of_nonneg_right s (Many38.signs h l).2.1]
#print axioms radius_cap
#print axioms states
#print axioms stability
end Joint42
end
end LimitPath
