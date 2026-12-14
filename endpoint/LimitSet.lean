import Window
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}


def admits (h : ℕ) := 0<h ∧ ∃ z w : ℤ, 0<z ∧ 0≤w ∧
    (Pell.norm z w=8*(h:ℤ)+1 ∨ Pell.norm z w=8*(h:ℤ)-1)

def limitAt (y : ℝ) := ∀ ε : ℝ, 0<ε → ∀ N : ℕ, ∃ n : ℕ, N≤n ∧
  ∃ p : ℝ, Threshold n p ∧ |(n:ℝ)^2*p-y|<ε

theorem fromHit (a : Hit n h j z w) : admits h := by
  have e := a.norm;have u := a.zpos;have v := a.wpos
  refine ⟨a.pos,?_⟩
  have r := EndPell.flip_norm z w
  cases j <;> simp only [Row.N] at e
  · refine ⟨z+2*w,z+w,by omega,by omega,Or.inl ?_⟩
    change Pell.norm (z+2*w) (z+w)=_ at r;omega
  · exact ⟨z,w,u,v,Or.inr e⟩
  · exact ⟨z,w,u,v,Or.inl e⟩
  · refine ⟨z+2*w,z+w,by omega,by omega,Or.inr ?_⟩
    change Pell.norm (z+2*w) (z+w)=_ at r;omega

theorem many (a : admits h) (m : ℕ) : ∃ n j z w, m≤n ∧ Hit n h j z w := by
  obtain ⟨pos,z,w,hz,hw,nm⟩ := a
  have r : ∃ j : Row, j.lag=0 ∧ Pell.norm z w=j.N h := by
    rcases nm with k|k
    · exact ⟨.C,rfl,k⟩
    · exact ⟨.B,rfl,k⟩
  obtain ⟨j,l,b⟩ := r
  have grow (k : ℕ) :
      (k:ℤ)<(Pell.orbit (z,w) k).1 ∧ 0≤(Pell.orbit (z,w) k).2 := by
    induction k with
    | zero => exact ⟨hz,hw⟩
    | succ k ih => simp only [Pell.orbit,Pell.step,Int.natCast_succ];omega
  let u := Pell.orbit (z,w) m
  have g : (m:ℤ)<u.1 ∧ 0≤u.2 := grow m
  exact ⟨(u.1+u.2).toNat,j,u.1,u.2,by omega,⟨pos,by omega,g.2,by omega,
    (Pell.orbit_norm (z,w) m).trans b⟩⟩

theorem realized (a : admits h) : limitAt (K*h) := by
  intro ε e N
  obtain ⟨m,hm⟩ := exists_nat_gt (600*h/ε)
  obtain ⟨n,j,z,w,g,hz⟩ := many a (m+N+bound*h+bound)
  have hn : bound≤n := by omega
  have r := (close_back hz (by omega)).err.1
  have l : (m:ℝ)≤n := by exact_mod_cast (show m≤n by omega)
  have d := (div_lt_iff₀ e).mp (hm.trans_le l)
  exact ⟨n,by omega,probability n,(ready hn).2.2.2,
    lt_of_mul_lt_mul_left (r.trans_lt d) (Nat.cast_nonneg n)⟩

private theorem nearby {y : ℝ} (a : limitAt y) {ε : ℝ} (e : 0<ε) (u : ε≤1) :
    ∃ h, admits h ∧ |K*h-y|<ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((bound:ℝ)*(|y|+1)) (1200*(|y|+1)/ε))
  obtain ⟨n,l,p,hp,g⟩ := a (ε/2) (by positivity) (m+bound)
  obtain ⟨_,_,nn,ok⟩ := ready (n:=n) (by omega)
  rw [threshold_unique hp ok] at g
  change |W n-y|<ε/2 at g
  have z := abs_lt.mp g
  have l' : (m:ℝ)≤n := by exact_mod_cast (show m≤n by omega)
  have sl := lt_of_lt_of_le hm l'
  have w : W n≤|y|+1 := by linarith only [z.2,u,le_abs_self y]
  have s := (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) bound)).trans
    ((max_lt_iff.mp sl).1.le)
  obtain ⟨h,j,_,_,hit,c⟩ := close_fwd (by omega) s
  have q := c.err
  have b := abs_lt.mp q.2.1
  have hh : 1≤(h:ℝ) := by exact_mod_cast hit.pos
  have k : (h:ℝ)≤|y|+1 := by
    linarith only [hh,b.1,w,mul_le_mul_of_nonneg_right scale.1.le (Nat.cast_nonneg (α:=ℝ) h)]
  have g₀ := (div_lt_iff₀ e).mp (max_lt_iff.mp sl).2
  have small : |W n-K*h|<ε/2 :=
    lt_of_mul_lt_mul_left (by linarith only [q.1,k,g₀] : (n:ℝ)*|W n-K*h|<n*(ε/2))
      (Nat.cast_nonneg n)
  refine ⟨h,fromHit hit,?_⟩
  rw [abs_lt];constructor <;> linarith only [z,abs_lt.mp small]

theorem isolated {y : ℝ} {u v : ℕ} (a : |K*u-y|<1) (b : |K*v-y|<1) : u=v := by
  rw [abs_lt] at a b
  rcases lt_trichotomy u v with e|e|e
  · have c : (u:ℝ)+1≤v := by exact_mod_cast e
    linarith only [a,b,mul_le_mul_of_nonneg_left c (show 0≤K by linarith [scale.1]),scale.1]
  · exact e
  · have c : (v:ℝ)+1≤u := by exact_mod_cast e
    linarith only [a,b,mul_le_mul_of_nonneg_left c (show 0≤K by linarith [scale.1]),scale.1]

theorem spectrum (y : ℝ) : limitAt y ↔ ∃ h, admits h ∧ y=K*h := by
  constructor
  · intro l
    obtain ⟨h,a,b⟩ := nearby l zero_lt_one le_rfl
    refine ⟨h,a,?_⟩
    by_contra e
    have p := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))
    obtain ⟨g,_,q⟩ := nearby l p b.le
    have hg := isolated b (q.trans b)
    rw [hg] at q; exact lt_irrefl _ q
  · rintro ⟨h,a,rfl⟩;exact realized a

theorem level (h : ℕ) : limitAt (K*h) ↔ admits h := by
  refine ⟨fun y => ?_,realized⟩
  obtain ⟨j,a,e⟩ := (spectrum _).mp y
  have g : h=j := by exact_mod_cast (mul_left_cancel₀ (show K≠0 by linarith [scale.1]) e)
  exact g.symm ▸ a

theorem first_gap : (∀ h : ℕ, 1≤h → h≤6 → limitAt (K*h)) ∧ ¬limitAt (K*7) := by
  constructor
  · intro h hn hg
    exact realized ⟨hn,EndPell.first_six h (by omega) (by omega)⟩
  · rw [←show ((7:ℕ):ℝ)=7 by norm_num,level]
    rintro ⟨_,z,w,_,_,r⟩
    have k := EndPell.no_seventh_level z w;omega

#print axioms spectrum
#print axioms first_gap
end Ends
