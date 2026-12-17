import Odds21
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace Reentry.Terminal
variable {v w u : Profile} {x y z M D : ℝ}

structure Swap (M : ℝ) (v w : Profile) (x y : ℝ) : Prop where
  pos : 0<x
  rise : x<y
  high : M≤x^2
  lowS : (v.s:ℝ)≤M
  highS : (w.s:ℝ)≤M
  left : score w x<score v x
  right : score v y<score w y

theorem Swap.cross (s : Swap M v w x y) :
    (C v w:ℝ)*x*y < A v w := by
  have h:0<gap v w x:=by rw [diff];exact sub_pos.mpr s.left
  have g:gap v w y<0:=by rw [diff];exact sub_neg.mpr s.right
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr s.rise.le)
  unfold gap at h g
  linarith only [mul_pos (s.pos.trans s.rise) h,mul_neg_of_pos_of_neg s.pos g]

theorem Swap.ordered (s : Swap M v w x y) : v.u≤w.u := by
  by_contra! h
  have p : (1:ℝ)≤C v w:=by exact_mod_cast (show 1≤C v w by unfold C; omega)
  have a : (A v w:ℝ)≤M:=by
    simp only [A,Int.cast_sub,Int.cast_natCast]
    linarith only [s.lowS,Nat.cast_nonneg (α:=ℝ) w.s]
  linarith only [s.cross,s.high,a,mul_le_mul_of_nonneg_right p
    (mul_pos s.pos (s.pos.trans s.rise)).le,mul_lt_mul_of_pos_left s.rise s.pos]

theorem Swap.flat (s : Swap M v w x y) (e : v.u=w.u) :
    0<(A v w:ℝ) ∧ (A v w:ℝ)*(1/y)<B v w ∧ (B v w:ℝ)<A v w*(1/x) := by
  have h:0<gap v w x:=by rw [diff];exact sub_pos.mpr s.left
  have g:gap v w y<0:=by rw [diff];exact sub_neg.mpr s.right
  have q:(C v w:ℝ)=0:=by simp [C,e]
  have k:=s.cross
  simp only [gap,q,zero_mul,add_zero] at h g k
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (s.pos.trans s.rise),
    ← mul_div_assoc,mul_one,lt_div_iff₀ s.pos]
  exact ⟨k,by linarith only [g],by linarith only [h]⟩

theorem separated (s : Swap M v w x y) (t : Swap M w u y z)
    (a : v.u=w.u) (b : w.u=u.u) (c : (A v w:ℝ)≤D) (d : (A w u:ℝ)≤D) :
    1 ≤ D^2*(1/x-1/z) := by
  obtain ⟨i,j,k⟩:=s.flat a
  obtain ⟨f,g,h⟩:=t.flat b
  have diff : 0<(B v w:ℝ)*A w u-B w u*A v w := by
    linarith only [mul_lt_mul_of_pos_right j f,mul_lt_mul_of_pos_right h i]
  have step : (1:ℝ)≤(B v w:ℝ)*A w u-B w u*A v w := by
    have l:0<B v w*A w u-B w u*A v w:=by exact_mod_cast diff
    exact_mod_cast (show 1≤B v w*A w u-B w u*A v w by omega)
  have m : (A v w:ℝ)*A w u ≤ D^2 := by
    rw [pow_two]
    exact mul_le_mul c d f.le (i.le.trans c)
  have r := one_div_le_one_div_of_le s.pos (s.rise.trans t.rise).le
  linarith only [step,mul_lt_mul_of_pos_right k f,mul_lt_mul_of_pos_right g i,
    mul_le_mul_of_nonneg_right m (sub_nonneg.mpr r)]

def weight (M D : ℝ) (v : Profile) (x : ℝ) :=
  (M+D)*v.u-v.s-D^3*(1/x)

theorem advance (h : 0<D) (i : 0<x) (j : x<z)
    (_a : (v.s:ℝ)≤M) (b : (u.s:ℝ)≤M) (k : v.u≤u.u) :
    weight M D v x≤weight M D u z ∧
    (v.u<u.u → weight M D v x+D≤weight M D u z) ∨ v.u=u.u := by
  rcases k.eq_or_lt with eq|lt
  · exact Or.inr eq
  have g:(v.u:ℝ)+1≤u.u:=by exact_mod_cast lt
  have t:=mul_le_mul_of_nonneg_left g
    (add_nonneg ((Nat.cast_nonneg _).trans b) h.le)
  have r:=mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le i j.le)
    (by positivity : 0≤D^3)
  left
  unfold weight
  constructor
  · linarith only [b,t,r,h,Nat.cast_nonneg (α:=ℝ) v.s]
  · intro _
    linarith only [b,t,r,Nat.cast_nonneg (α:=ℝ) v.s]

theorem Swap.weak (s : Swap M v w x y) (h : 0<D) :
    weight M D v x≤weight M D w y := by
  rcases advance (v:=v) (u:=w) h s.pos s.rise s.lowS s.highS s.ordered with p|e
  · exact p.1
  have g:=(s.flat e).1
  simp only [A,Int.cast_sub,Int.cast_natCast] at g
  unfold weight
  rw [e]
  linarith only [g,mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le s.pos s.rise.le)
    (by positivity : 0≤D^3)]

theorem pair_step (s : Swap M v w x y) (t : Swap M w u y z) (h : 0<D) :
    weight M D v x+D≤weight M D u z := by
  have a:=s.ordered
  have b:=t.ordered
  rcases (a.trans b).eq_or_lt with e|lt
  · have k:=le_antisymm a (by omega)
    have l:=le_antisymm b (by omega)
    have g:=(s.flat k).1
    have j:=(t.flat l).1
    have r:=mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le s.pos (s.rise.trans t.rise).le)
      (by positivity : 0≤D^3)
    unfold weight
    rw [e]
    by_cases m : (A v w:ℝ)≤D ∧ (A w u:ℝ)≤D
    · have f:=mul_le_mul_of_nonneg_left (separated s t k l m.1 m.2) h.le
      simp only [A,Int.cast_sub,Int.cast_natCast] at g j
      linarith only [g,j,f]
    · simp only [A,Int.cast_sub,Int.cast_natCast] at g j m
      by_cases p:(v.s:ℝ)-w.s≤D
      · have q:=not_le.mp (fun d=>m ⟨p,d⟩)
        linarith only [g,q,r]
      · linarith only [not_le.mp p,j,r]
  · rcases advance (v:=v) (u:=u) h s.pos (s.rise.trans t.rise) s.lowS t.highS (a.trans b) with p|e
    · exact p.2 lt
    · omega

#print axioms Swap.ordered
#print axioms separated
#print axioms pair_step
end Reentry.Terminal
