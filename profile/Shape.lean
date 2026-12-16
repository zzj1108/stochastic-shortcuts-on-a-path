import Minimum
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p : ℝ} {u : Trio}
def sigma (p : ℝ) := Real.sqrt (32000000*p^3)
def slack (p : ℝ) := 800000000*p^2
def width (p : ℝ) := 5*sigma p+2*slack p

theorem sigma_nonneg (p : ℝ) : 0≤sigma p := Real.sqrt_nonneg _
theorem sigma_sq (hp : 0≤p) : sigma p ^2=32000000*p^3 := Real.sq_sqrt (by positivity)
theorem slack_nonneg (p : ℝ) : 0≤slack p := by unfold slack;positivity

theorem optimum_axes (hp : SmallP p) (hu : Best u p) :
    (∀ i, radius (u i)≤V*p+sigma p) ∧
    ∃ i j k, Order3 i j k ∧ dt (u i) ≤ dt (u j) ∧ dt (u j) ≤ dt (u k) ∧
      Fits (V*p) (sigma p) (dt (u i)) (dt (u j)) (dt (u k)) := by
  obtain ⟨m,n,_⟩:=opt_errors hp hu
  rw [← sigma_sq hp.1.le] at m n
  have h := mul_nonneg param.2.2.2.2.1.le hp.1.le
  refine ⟨?_,err_fit _ (sigma_nonneg p) m⟩
  intro i
  rw [rad_eq]
  exact max_le (err_sup _ h (sigma_nonneg p) m i) (err_sup _ h (sigma_nonneg p) n i)

theorem distinct_cases (i j : Fin 3) (h : i≠j) :
    (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) ∨
    (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by omega

theorem opt_pair (hp : SmallP p) (hu : Best u p) (i j : Fin 3) (h : i≠j) :
    mismatch (u i) (u j)≤slack p := by
  have t := (opt_errors hp hu).2.2
  unfold fees at t
  have q : mismatch (u 0) (u 1) ≤ slack p ∧ mismatch (u 0) (u 2) ≤ slack p ∧
      mismatch (u 1) (u 2)≤slack p := by
    unfold slack
    have a:=fee_nn (u 0) (u 1)
    have b:=fee_nn (u 0) (u 2)
    have c:=fee_nn (u 1) (u 2)
    exact ⟨by linarith [fee_bound (u 0) (u 1)],by linarith [fee_bound (u 0) (u 2)],
      by linarith [fee_bound (u 1) (u 2)]⟩
  have s (x y : Edge) : mismatch x y=mismatch y x := by
    unfold mismatch
    rw [abs_sub_comm (dt x),abs_sub_comm (dz x)]
  rcases distinct_cases i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q.1
  · exact q.2.1
  · exact q.2.2
  · rw [s];exact q.1
  · rw [s];exact q.2.1
  · rw [s];exact q.2.2

theorem diameter_bound (hp : SmallP p) (hu : Best u p) :
    |diam u-2*V*p| ≤ 2*sigma p := by
  obtain ⟨r,i,j,k,h,_,_,x,_,z⟩ := optimum_axes hp hu
  have e (l m : Fin 3) : delta (u l) (u m)≤2*V*p+2*sigma p := by
    have t:=delta_tri (u l) anchor (u m)
    rw [delta_sym anchor] at t
    have a:=r l
    have b:=r m
    unfold radius at a b
    linarith
  have q : delta (u i) (u k) ≤ diam u := by
    have a : delta (u 0) (u 1)≤diam u ∧ delta (u 0) (u 2)≤diam u ∧ delta (u 1) (u 2)≤diam u :=
      ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩
    rcases distinct_cases i k h.2.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a.1
    · exact a.2.1
    · exact a.2.2
    · rw [delta_sym];exact a.1
    · rw [delta_sym];exact a.2.1
    · rw [delta_sym];exact a.2.2
  rw [abs_le]
  constructor
  · unfold dt at x z
    unfold delta at q
    linarith only [q,abs_le.mp x,abs_le.mp z,le_abs_self ((u i).1-(u k).1),
      neg_le_abs ((u i).2-(u k).2)]
  · exact sub_le_iff_le_add.mpr (by rw [add_comm];exact max_le (e 0 1) (max_le (e 0 2) (e 1 2)))

theorem sync {x y z a b c h d t : ℝ} (f : Fits h d x y z) (g : a≤c)
    (ha : |a|≤h+d) (hc : |c|≤h+d)
    (p1 : abs (|x-y|-|a-b|)≤t) (p2 : abs (|x-z|-|a-c|)≤t)
    (p3 : abs (|y-z|-|b-c|)≤t) (_ht : 0≤t) (_hd : 0≤d) (hh : 0≤h) :
    Fits h (5*d+2*t) a b c := by
  have u:=abs_le.mp f.1
  have v:=abs_le.mp f.2.1
  have w:=abs_le.mp f.2.2
  rw [abs_of_nonpos (sub_nonpos.mpr g)] at p2
  have m : 2*h-2*d-t≤c-a := by linarith only [u,w,abs_le.mp p2,neg_le_abs (x-z)]
  have i : |x-y|≤h+2*d := abs_le.mpr ⟨by linarith,by linarith⟩
  have k : |y-z|≤h+2*d := abs_le.mpr ⟨by linarith,by linarith⟩
  have l:=abs_le.mp ha
  have r:=abs_le.mp hc
  have s : |a-b|≤h+2*d+t := by linarith only [i,abs_le.mp p1]
  have j : |b-c|≤h+2*d+t := by linarith only [k,abs_le.mp p3]
  unfold Fits
  rw [abs_le,abs_le,abs_le]
  have S:=abs_le.mp s
  have G:=abs_le.mp j
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [l,r,m,S,G,_ht,_hd,hh]

def Aligned (u : Trio) (h d : ℝ) :=
  ∃ i j k, Order3 i j k ∧ dt (u i) ≤ dt (u j) ∧ dt (u j) ≤ dt (u k) ∧
      Fits h d (dt (u i)) (dt (u j)) (dt (u k)) ∧
    (Fits h d (dz (u i)) (dz (u j)) (dz (u k)) ∨
     Fits h d (-dz (u i)) (-dz (u j)) (-dz (u k)))

theorem shape (hp : SmallP p) (hu : Best u p) : Aligned u (V*p) (width p) := by
  obtain ⟨r,i,j,k,h,s1,s2,f⟩:=optimum_axes hp hu
  have a (l : Fin 3) := (max_le_iff.mp ((rad_eq _) ▸ r l : max |dt (u l)| |dz (u l)| ≤ V*p+sigma p)).2
  have m := opt_pair hp hu i j h.1
  have n := opt_pair hp hu i k h.2.1
  have q := opt_pair hp hu j k h.2.2
  have d:=sigma_nonneg p
  have t:=slack_nonneg p
  have z:=mul_nonneg param.2.2.2.2.1.le hp.1.le
  have b : sigma p≤width p := by unfold width;linarith
  refine ⟨i,j,k,h,s1,s2,⟨f.1.trans b,f.2.1.trans b,f.2.2.trans b⟩,?_⟩
  rcases le_total (dz (u i)) (dz (u k)) with g|g
  · exact Or.inl (sync f g (a i) (a k) m n q t d z)
  · have e (v w : ℝ) : abs (-v- -w)=|v-w| := by rw [show -v- -w= -(v-w) by ring,abs_neg]
    right
    apply sync f (neg_le_neg g) _ _ _ _ _ t d z
    · rw [abs_neg];exact a i
    · rw [abs_neg];exact a k
    · rw [e];exact m
    · rw [e];exact n
    · rw [e];exact q
#print axioms diameter_bound
#print axioms shape
end
end LimitPath
