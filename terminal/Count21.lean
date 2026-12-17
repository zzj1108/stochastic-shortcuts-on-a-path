import Sweep21
import Steps21
import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section
namespace Reentry.Terminal
variable {w : ℕ→Profile} {x : ℕ→ℝ} {m n : ℕ} {D M t : ℝ}

theorem accumulate (s : ∀ i, i<m → Swap M (w i) (w (i+1)) (x i) (x (i+1)))
    (h : 0<D) :
    m*D≤ D + 2*(weight M D (w m) (x m)-weight M D (w 0) (x 0)) := by
  have f (j:ℕ) (l:j≤m) : j*D≤D+2*(weight M D (w j) (x j)-weight M D (w 0) (x 0)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 => simp;exact h.le
      | 1 =>
        have g:=(s 0 (by omega)).weak h
        norm_num only [Nat.cast_one,one_mul]
        linarith only [g]
      | k+2 =>
        have a:=ih k (by omega) (by omega)
        have b:=pair_step (s k (by omega)) (s (k+1) (by omega)) h
        push_cast
        linarith only [a,b]
  exact f m le_rfl

theorem size_limits {v : Profile} (f : Path.feasible n v) (n2 : t^2=n) :
    (v.s:ℝ)≤t^6/4 ∧ (v.t:ℝ)≤t^6/2 := by
  have i:(↑(n-1):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
  have j:(↑(2*n-1):ℝ)≤2*(n:ℝ):=by exact_mod_cast Nat.sub_le (2*n) 1
  have k:8*(v.s:ℝ)≤(n:ℝ)*↑(n-1)*↑(2*n-1):=by exact_mod_cast path_single f
  have g:=mul_le_mul (mul_le_mul_of_nonneg_left i (Nat.cast_nonneg n)) j
    (Nat.cast_nonneg _) (by positivity)
  have r:(n:ℝ)^3=t^6:=by rw [←n2];ring
  obtain ⟨_,a,b⟩:=Profile.bounds (Path.valid v f)
  have u : 6*(Path.capacity n:ℝ)+3*(n:ℝ)^2=(n:ℝ)^3+2*n:=by exact_mod_cast Path.cubic n
  have q : 2*(n:ℝ)≤3*(n:ℝ)^2:=by
    by_cases z:n=0
    · simp [z]
    · have y : 1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
      nlinarith only [y]
  constructor <;> linarith only [k,g,r,a,b,u,q]

theorem u_range {v u : Profile} {z : ℝ}
    (ht : 2≤t) (hx : t^3/2≤z) (s : (v.s:ℝ)≤t^6/4) (p : (v.t:ℝ)≤t^6/2)
    (f : score u z≤score v z) : (u.u:ℝ)-v.u ≤ t^3+1 := by
  have l:0<t:=by linarith
  have x:0<z:=lt_of_lt_of_le (by positivity) hx
  have q:=pow_le_pow_left₀ (by positivity : 0≤t^3/2) hx 2
  have j:=mul_le_mul_of_nonneg_right hx (by positivity : 0≤t^3*z)
  unfold score at f
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos x)
  linarith only [s,mul_le_mul_of_nonneg_right p x.le,q,j,f,
    Nat.cast_nonneg (α:=ℝ) u.s,mul_nonneg (Nat.cast_nonneg u.t) x.le]

theorem combine_count {v u : Profile} {y z : ℝ}
    (ht : 2≤t) (hx : t^3/2≤y) (hz : 0<z)
    (s : (v.s:ℝ)≤t^6/4) (p : (u.u:ℝ)-v.u ≤ t^3+1)
    (a : m*(t^4/2)≤t^4/2 + 2*(weight (t^6/4) (t^4/2) u z-weight (t^6/4) (t^4/2) v y)) :
    (m:ℝ)≤3*t^5 := by
  have l:0<t:=by linarith
  have h : (m:ℝ)≤2*t^5+2*t^3+2*t^2+3 := by
    have q:=mul_le_mul_of_nonneg_left p (by positivity : 0≤t^6/4+t^4/2)
    have r:=one_div_le_one_div_of_le (by positivity : 0<t^3/2) hx
    have b:=mul_le_mul_of_nonneg_left r (by positivity : 0≤(t^4/2)^3)
    rw [show (t^4/2)^3*(1/(t^3/2))=t^9/4 by field_simp;ring] at b
    unfold weight at a
    apply le_of_mul_le_mul_right _ (by positivity : 0<t^4/2)
    linarith only [q,a,s,b,Nat.cast_nonneg (α:=ℝ) u.s,show 0≤(t^4/2)^3*(1/z) by positivity]
  have q:=sub_nonneg.mpr ht
  linarith only [h,q,pow_nonneg q 2,pow_nonneg q 3,pow_nonneg q 4,pow_nonneg q 5]

/-- A strict phase is represented by one observation, with distinct successive leaders. -/
structure Leaders (n m : ℕ) (w : ℕ→Profile) (x : ℕ→ℝ) : Prop where
  high : ∀ i, i≤m → (Real.sqrt n)^3/2≤x i
  feasible : ∀ i, i≤m → Path.feasible n (w i)
  leads : ∀ i, i≤m → ∀ v, Path.feasible n v → w i≠v → score v (x i)<score (w i) (x i)
  change : ∀ i, i<m → x i<x (i+1) ∧ w i≠w (i+1)

theorem swap_of_leaders (hn : 4≤n) (r : Leaders n m w x)
    (i:ℕ) (hi:i<m) :
    Swap ((Real.sqrt n)^6/4) (w i) (w (i+1)) (x i) (x (i+1)) := by
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have a:=Real.sq_sqrt np.le
  have l:=r.high i hi.le
  have b:=r.change i hi
  have h : (Real.sqrt n)^6/4≤(x i)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity : 0≤(Real.sqrt n)^3/2) l 2]
  exact ⟨lt_of_lt_of_le (by positivity) l,b.1,h,(size_limits (r.feasible i hi.le) a).1,
    (size_limits (r.feasible (i+1) hi) a).1,
    r.leads i hi.le _ (r.feasible (i+1) hi) b.2,
    r.leads (i+1) hi _ (r.feasible i hi.le) b.2.symm⟩

theorem high_switches (hn : 4≤n) (r : Leaders n m w x) :
    (m:ℝ)≤3*(Real.sqrt n)^5 := by
  let t:=Real.sqrt n
  have k:t^2=n:=Real.sq_sqrt (Nat.cast_nonneg n)
  have l:2≤t:=by
    have g:(4:ℝ)≤n:=by exact_mod_cast hn
    have z:0≤t:=Real.sqrt_nonneg _
    nlinarith only [z,g,k]
  have o:0<t:=by linarith
  obtain ⟨a,b⟩:=size_limits (r.feasible 0 (by omega)) k
  have s:score (w m) (x 0)≤score (w 0) (x 0):= by
    by_cases p:w 0=w m
    · rw [p]
    exact (r.leads 0 (by omega) _ (r.feasible m le_rfl) p).le
  have e:=u_range l (r.high 0 (by omega)) a b s
  have g:0<x m:=lt_of_lt_of_le (by positivity : 0<t^3/2) (r.high m le_rfl)
  exact combine_count l (r.high 0 (by omega)) g a e
    (accumulate (swap_of_leaders hn r) (by positivity : 0<t^4/2))

#print axioms accumulate
#print axioms high_switches
end Reentry.Terminal
