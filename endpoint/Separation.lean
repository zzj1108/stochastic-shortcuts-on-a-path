import CountBridge
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}

private theorem descent (a b : ℕ) (e : a*a=2*(b*b)) : a=0 ∧ b=0 := by
  by_cases h : b=0
  · subst b;simp at e;exact ⟨e,rfl⟩
  have p : b≤a := by nlinarith
  have q : a<2*b := by
    by_contra! e₁
    have bp : 0<b := Nat.pos_of_ne_zero h
    nlinarith [Nat.mul_le_mul e₁ e₁,Nat.mul_pos bp bp]
  have t : (2*b-a)*(2*b-a)=2*((a-b)*(a-b)) := by
    have u : (2*b-a:ℕ)+a=2*b := by omega
    have v : (a-b:ℕ)+b=a := by omega
    zify at u v e ⊢
    rw [show ((2*b-a:ℕ):ℤ)=2*b-a by omega,show ((a-b:ℕ):ℤ)=a-b by omega]
    nlinarith
  have v := descent (2*b-a) (a-b) t
  omega
termination_by b
decreasing_by omega

private theorem lattice (a b : ℤ) (e : a≠0 ∨ b≠0) :
    1≤|(a:ℝ)-R*b| * |(a:ℝ)+R*b| := by
  have v : a*a≠2*(b*b) := by
    intro h
    have t := congrArg Int.natAbs h
    simp only [Int.natAbs_mul] at t
    have g := descent a.natAbs b.natAbs t
    omega
  have s : 1≤|a*a-2*(b*b)| := by rcases lt_or_gt_of_ne v with l|l <;>
    first | exact le_trans (by omega) (le_abs_self _) | exact le_trans (by omega) (neg_le_abs _)
  rw [←abs_mul, show ((a:ℝ)-R*b)*(a+R*b)=a*a-2*((b:ℝ)*b) by
    linear_combination -((b:ℝ)^2)*rsq]
  exact_mod_cast s

private theorem nearLine (a : Hit n h j z w) (c : h≤J) (l : T J<(n:ℝ)) :
    (n:ℝ)*|(z:ℝ)-R*w|≤18*J := by
  have hj := a.pos.trans_le c
  have hn : 100000000≤(n:ℝ) := by exact_mod_cast boundNat.trans (above hj l).1
  have hw : 0≤(w:ℝ) := by exact_mod_cast a.wpos
  have ns : (n:ℝ)=z+w+(j.lag:ℝ) := by exact_mod_cast a.size
  have lag : (j.lag:ℝ)≤2 := by exact_mod_cast (show j.lag≤2 by cases j <;> decide)
  have lo : (n:ℝ)/2≤z+R*w := by nlinarith [rb.1]
  have bd : |(z:ℝ)*z-2*(w*w:ℝ)|≤9*J := by
    have v : |z*z-2*(w*w)|≤9*(J:ℤ) := by
      change |Pell.norm z w|≤_
      rw [a.norm,abs_le]; have := a.pos
      cases j <;> simp only [Row.N] <;> omega
    exact_mod_cast v
  have mul := mul_le_mul_of_nonneg_right lo (abs_nonneg ((z:ℝ)-R*w))
  rw [←abs_of_pos (show 0<(z:ℝ)+R*w by linarith),←abs_mul,
    show ((z:ℝ)+R*w)*(z-R*w)=z*z-2*(w*w:ℝ) by linear_combination -((w:ℝ)^2)*rsq] at mul
  linarith only [mul,bd]

private theorem difference {k : ℕ} {i : Row} (a : Hit n h j z w) (b : Hit m k i x y)
    (e : n<m) : x-z≠0 ∨ y-w≠0 := by
  by_contra! u
  have v : x=z := by omega
  have d : y=w := by omega
  subst x;subst y
  have l := a.norm.symm.trans b.norm
  have r := a.size;have t := b.size;have g := a.pos;have o := b.pos
  cases j <;> cases i <;> simp only [Row.lag,Row.N] at l r t <;> omega

private theorem extractHit (hj : 0<J) (l : T J<(n:ℝ)) (v : visitsAt (K*J) n) :
    ∃ h j z w, h≤J ∧ Hit n h j z w := by
  obtain ⟨b,a,k,e⟩ := project hj l (((realVisit (above hj l).1).mp v).trans (by linarith))
  have r := mem_cat.mp a
  have u := Ticket.hit r k
  rw [e] at u
  exact ⟨_,_,_,_,r.cap,u⟩

theorem separated (hj : 0<J) (l : T J<(n:ℝ)) (nm : n<m)
    (u : visitsAt (K*J) n) (v : visitsAt (K*J) m) : n≤252*J*(m-n) := by
  have mn : (n:ℝ)+1≤m := by exact_mod_cast nm
  obtain ⟨h,j,z,w,hj',a⟩ := extractHit hj l u
  have lm : T J<(m:ℝ) := by linarith only [l,mn]
  obtain ⟨k,i,x,y,kj,b⟩ := extractHit hj lm v
  have g := lattice _ _ (difference a b nm)
  push_cast at g
  have np := (above hj l).2.2
  have bd : 36*(J:ℝ)≤n := by
    unfold T floorSize at l;linarith only [l,mul_le_mul_of_nonneg_right bounds.1 (Nat.cast_nonneg (α:=ℝ) J)]
  have pa := nearLine a hj' l
  have pb := (mul_le_mul_of_nonneg_right (show (n:ℝ)≤m by linarith only [mn])
    (abs_nonneg ((x:ℝ)-R*y))).trans (nearLine b kj lm)
  have small : (n:ℝ)*|(x:ℝ)-z-R*(y-w:ℝ)|≤36*J := by
    rw [show (x:ℝ)-z-R*(y-w:ℝ)=(x-R*y)-(z-R*w) by ring]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) np.le).trans (by linarith only [pa,pb])
  have dl := abs_le.mp (le_of_mul_le_mul_left (show (n:ℝ)*|(x:ℝ)-z-R*(y-w:ℝ)|≤n*1 by
    linarith only [small,bd]) np)
  have lags (r : Row) : 0≤(r.lag:ℝ) ∧ (r.lag:ℝ)≤2 := by cases r <;> norm_num [Row.lag]
  have ds : (m:ℝ)-n=((x:ℝ)-z)+(y-w:ℝ)+i.lag-j.lag := by
    exact_mod_cast (show (m:ℤ)-n=(x-z)+(y-w)+i.lag-j.lag by have := a.size;have := b.size;omega)
  have large : |(x:ℝ)-z+R*(y-w:ℝ)|≤7*((m:ℝ)-n) := by
    rw [abs_le]
    rcases le_total (0:ℝ) ((y:ℝ)-w) with t|t
    · have r := mul_le_mul_of_nonneg_right rb.2.le t
      constructor <;> linarith only [ds,dl,lags i,lags j,mn,t,r,mul_nonneg (show 0≤R by linarith [rb.1]) t]
    · have r := mul_le_mul_of_nonpos_right rb.2.le t
      constructor <;> linarith only [ds,dl,lags i,lags j,mn,t,r,mul_nonpos_of_nonneg_of_nonpos
        (show 0≤R by linarith [rb.1]) t]
  have f := mul_le_mul small large (abs_nonneg _) (by positivity)
  have y₀ : (n:ℝ)≤252*J*((m:ℝ)-n) := by linarith only [f,mul_le_mul_of_nonneg_left g np.le]
  rw [←Nat.cast_sub nm.le] at y₀
  exact_mod_cast y₀

#print axioms separated
end Ends
