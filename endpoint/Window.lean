import Equivalence
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

structure Close (n h : ℕ) (j : Row) : Prop where
  small : 100000*h≤n
  pos : 0<h
  lo : (h:ℝ)≤n*(sign j*(W n-K*h))
  hi : (n:ℝ)*(sign j*(W n-K*h))≤600*h
theorem close_of_eq (a : Hit n h j z w) (s : 100000*h≤n) (eq : probability n*V j h z w=8*h) :
    Close n h j := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := a.pos;omega)
  have hh : 0<(h:ℝ) := by exact_mod_cast a.pos
  obtain ⟨u,v⟩ := band a s
  obtain ⟨m,l⟩ := v_bounds a s
  have vp : 0<V j h z w := lt_of_lt_of_le (by positivity) m
  have ke := scale.2.2.2.2
  have kp : 0<K := by linarith [scale.1]
  have id : V j h z w*(W n-K*h)=(K*h)*(rho*(n:ℝ)^2-V j h z w) := by
    unfold W
    linear_combination (n:ℝ)^2*eq - (n:ℝ)^2*h*ke
  have id' : (n*(sign j*(W n-K*h)))*V j h z w=
      ((n:ℝ)*K*h)*(sign j*(rho*(n:ℝ)^2-V j h z w)) := by
    linear_combination (n:ℝ)*sign j*id
  have q : 0≤(n:ℝ)*K*h := by positivity
  refine ⟨s,a.pos,?_,?_⟩
  · apply le_of_mul_le_mul_right _ vp
    linarith only [id',mul_le_mul_of_nonneg_left u q,mul_le_mul_of_nonneg_left l hh.le,
      mul_le_mul_of_nonneg_right (show 2≤K by linarith [scale.1])
        (show 0≤(n:ℝ)^2*h by positivity)]
  · apply le_of_mul_le_mul_right _ vp
    linarith only [id',mul_le_mul_of_nonneg_left v q,mul_le_mul_of_nonneg_left m hh.le,
      mul_le_mul_of_nonneg_right (show K≤60 by linarith [scale.2.1])
        (show 0≤(n:ℝ)^2*h by positivity)]

theorem Close.err (a : Close n h j) :
    (n:ℝ)*|W n-K*h|≤600*h ∧ |W n-K*h|<1 ∧ (W n<K*h ↔ j=.D) ∧ W n≠K*h := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := a.small;have := a.pos;omega)
  have hh : 0<(h:ℝ) := by exact_mod_cast a.pos
  have s : 100000*(h:ℝ)≤n := by exact_mod_cast a.small
  have l := a.lo;have u := a.hi
  by_cases d : j=.D
  · rw [show sign j= -1 by rw [d];rfl] at l u
    have y : W n<K*h := by
      apply lt_of_mul_lt_mul_left _ hn.le
      linarith only [hh,l]
    rw [abs_of_neg (sub_neg.mpr y)]
    exact ⟨by linarith only [u],lt_of_mul_lt_mul_left (by linarith only [s,u,hh]) hn.le,
      iff_of_true y d,ne_of_lt y⟩
  · rw [show sign j=1 by simp [sign,d]] at l u
    have y : K*h<W n := by
      apply lt_of_mul_lt_mul_left _ hn.le
      linarith only [hh,l]
    rw [abs_of_pos (sub_pos.mpr y)]
    exact ⟨by linarith only [u],lt_of_mul_lt_mul_left (by linarith only [s,u,hh]) hn.le,
      iff_of_false (not_lt_of_ge y.le) d,ne_of_gt y⟩

theorem close_back (a : Hit n h j z w) (s : bound*h≤n) : Close n h j :=
  close_of_eq a ((Nat.mul_le_mul_right h (show 100000≤bound by have := boundNat;omega)).trans s)
    (backward a s)

theorem close_fwd (a : bound≤n) (s : (bound:ℝ)*W n≤n) :
    ∃ h j z w, Hit n h j z w ∧ Close n h j := by
  obtain ⟨h,j,z,w,q,i,e⟩ := forward a s
  have r : 0≤W n := by
    have h₀ : 0<(h:ℝ) := by exact_mod_cast q.pos
    linarith only [h₀,i]
  have g : 100000*(h:ℝ)≤n := by linarith only [i,r,mul_le_mul_of_nonneg_right bounds.1 r,s]
  exact ⟨h,j,z,w,q,close_of_eq q (by exact_mod_cast g) e⟩

theorem Close.only {k : ℕ} {i : Row} (x : Close n h j) (y : Close n k i) : h=k := by
  have a := abs_lt.mp x.err.2.1
  have b := abs_lt.mp y.err.2.1
  rcases lt_trichotomy h k with e|e|e
  · have u : (h:ℝ)+1≤k := by exact_mod_cast e
    linarith only [a.1,b.2,a.2,b.1,mul_le_mul_of_nonneg_left u (show 0≤K by linarith [scale.1]),scale.1]
  · exact e
  · have u : (k:ℝ)+1≤h := by exact_mod_cast e
    linarith only [a.1,b.2,a.2,b.1,mul_le_mul_of_nonneg_left u (show 0≤K by linarith [scale.1]),scale.1]

theorem Hit.unique {i : Row} {x y : ℤ} (a : Hit n h j z w) (b : Hit n h i x y)
    (s : 100000*h≤n) : j=i ∧ z=x ∧ w=y := by
  have az := abs_le.mp (a.offset s);have bx := abs_le.mp (b.offset s)
  have l : 0≤(j.lag:ℝ) ∧ (j.lag:ℝ)≤2 := by cases j <;> norm_num [Row.lag]
  have r : 0≤(i.lag:ℝ) ∧ (i.lag:ℝ)≤2 := by cases i <;> norm_num [Row.lag]
  have bd (v : ℝ) (o : 0≤v ∧ v≤2) : 0≤(2-R)*v ∧ (2-R)*v≤3/2 := by
    constructor <;> nlinarith [o.1,o.2,rb.1,rb.2]
  have u := bd _ l; have v := bd _ r
  have m : z<x+2 ∧ x<z+2 := by
    exact_mod_cast (show (z:ℝ)<x+2 ∧ (x:ℝ)<z+2 by constructor <;> linarith only [az,bx,u,v])
  have p := a.parity;have q := b.parity
  have c := a.size;have d := b.size
  have e : z=x := by
    cases j <;> cases i <;> simp only [Row.parity,Row.shift] at p q <;> omega
  subst x
  have ll : j.lag=i.lag := by
    cases j <;> cases i <;> first | rfl |
      (exfalso; norm_num [Row.lag] at az bx;linarith only [az,bx,rb.2])
  have ji : j=i := by
    cases j <;> cases i <;> first | rfl |
      (simp only [Row.parity,Row.lag] at p q ll; omega)
  exact ⟨ji,rfl,by omega⟩

#print axioms close_fwd
#print axioms close_back
#print axioms Hit.unique
end Ends
