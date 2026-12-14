import Mesh
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry.Sharp

def k (n : ℕ) := 3*n+2
def R (n : ℕ) := (n+1)*(3*n+4)
def H (n : ℕ) := R n+1
def M (n : ℕ) := 3*R n
def I (n : ℕ) := k n*(k n+2)
def C (n : ℕ) := k n*(n+1)
def A (n : ℕ) : Profile := ⟨3*C n,3*C n,H n⟩
def B (n : ℕ) : Profile := ⟨0,3*R n-1,R n⟩
def family (n : ℕ) (v : Profile) := v=A n ∨ v=B n

/-- Three singleton payoffs followed by the payoffs of pairs 12, 13, 23 and the triple. -/
def game (h : ℕ) (v : Profile) :=
  ∃ a b c d e f g : ℕ, a≤d ∧ b≤d ∧ a≤e ∧ c≤e ∧ b≤f ∧ c≤f ∧
    d≤g ∧ e≤g ∧ f≤g ∧ g≤h ∧ v=⟨a+b+c,d+e+f,g⟩
theorem valid {h : ℕ} {v : Profile} (p : game h v) : Profile.allowed h v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := p
  simp only [Profile.allowed];omega

theorem scale (n : ℕ) : 1 ≤ R n ∧ 1<I n ∧ I n+2<M n ∧ M n=3*H n-3 ∧ n < H n := by
  have h : 1≤R n := by unfold R;nlinarith
  have i : 1<I n := by unfold I k;nlinarith
  have l : I n+2<M n := by unfold I k M R;nlinarith
  exact ⟨h,i,l,by unfold M H;omega,by unfold H R;nlinarith⟩

theorem games (n : ℕ) : ∀ v, family n v → game (H n) v := by
  have h := (scale n).1
  have t : C n≤H n := by unfold H R C k;nlinarith
  rintro _ (rfl|rfl)
  · refine ⟨C n,C n,C n,C n,C n,C n,H n,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,t,t,t,le_rfl,?_⟩
    unfold A;congr 1 <;> omega
  · refine ⟨0,0,0,R n,R n,R n-1,R n,by omega,by omega,by omega,by omega,by omega,by omega,
      le_rfl,le_rfl,by omega,by unfold H;omega,?_⟩
    unfold B;congr 1;omega

theorem factor (n : ℕ) (p : ℝ) :
    (M n:ℝ)*((A n).gain p-(B n).gain p)=p*(M n*p-I n)*(M n*p-I n-1) := by
  have r := (scale n).1
  simp only [A,B,Profile.gain,M,I,H,C,k,R,Nat.cast_sub (show 1≤3*((n+1)*(3*n+4)) by unfold R at r;omega)]
  push_cast;ring

theorem win (n : ℕ) (p : ℝ) (hp : 0≤p)
    (h : (M n:ℝ)*p≤I n ∨ (I n:ℝ)+1≤M n*p) : Best (family n) (A n) p := by
  refine ⟨Or.inl rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact le_rfl
  have t := (scale n).2.2.1
  have d : (0:ℝ)<M n := by exact_mod_cast (show 0<M n by omega)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ d
  rw [factor,mul_assoc]
  apply mul_nonneg hp
  rcases h with a|a
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [a]) (by linarith only [a])
  · exact mul_nonneg (by linarith only [a]) (by linarith only [a])

theorem sampled (n i : ℕ) : Best (family n) (A n) (gridPoint (M n) i) := by
  have t := (scale n).2.2.1
  have d : (0:ℝ)<M n := by exact_mod_cast (show 0<M n by omega)
  unfold gridPoint
  apply win _ _ (by positivity)
  rw [mul_div_cancel₀ _ d.ne']
  rcases le_or_gt i (I n) with a|a
  · left;exact_mod_cast a
  · right;exact_mod_cast (show I n+1≤i from a)

theorem missed (n : ℕ) :
    ∃ x z : ℝ, 0<x ∧ x<z ∧ z<1 ∧ Best (family n) (A n) x ∧ Best (family n) (A n) z ∧
      goodGrid (family n) (A n) x z (M n) ∧ hole (family n) (A n) x z := by
  obtain ⟨_,q,t,_,_⟩ := scale n
  have d : (0:ℝ)<M n := by exact_mod_cast (show 0<M n by omega)
  have e : (1:ℝ)<I n := by exact_mod_cast q
  have h : (I n:ℝ)+2<M n := by exact_mod_cast t
  let x := ((I n:ℝ)-1)/M n
  let z := ((I n:ℝ)+2)/M n
  let y := ((I n:ℝ)+1/2)/M n
  have px : 0<x := div_pos (sub_pos.mpr e) d
  have l : x<y := (div_lt_div_iff_of_pos_right d).mpr (by linarith)
  have u : y<z := (div_lt_div_iff_of_pos_right d).mpr (by linarith)
  have zx : z<1 := (div_lt_one d).mpr h
  refine ⟨x,z,px,l.trans u,zx,win n x px.le (Or.inl ?_),win n z (px.trans (l.trans u)).le (Or.inr ?_),
    fun i _ _ _=>sampled n i,y,l,u,?_⟩
  · unfold x;rw [mul_div_cancel₀ _ d.ne'];linarith
  · unfold z;rw [mul_div_cancel₀ _ d.ne'];linarith
  · intro b
    have s := mul_nonneg d.le (sub_nonneg.mpr (b.2 _ (Or.inr rfl)))
    have ey : (M n:ℝ)*y=I n+1/2 := mul_div_cancel₀ _ d.ne'
    rw [factor,ey] at s
    nlinarith only [s,px.trans l]

theorem sharp (N : ℕ) :
    ∃ h : ℕ, N<h ∧ ∃ (F : Profile → Prop) (v : Profile) (x z : ℝ),
      (∀ w, F w → game h w) ∧ 0<x ∧ x<z ∧ z<1 ∧ Best F v x ∧ Best F v z ∧
      goodGrid F v x z (3*h-3) ∧ hole F v x z := by
  obtain ⟨x,z,a,b,c,d,e,f,g⟩ := missed N
  have r := scale N
  refine ⟨H N,r.2.2.2.2,family N,A N,x,z,games N,a,b,c,d,e,?_,g⟩
  rw [←r.2.2.2.1];exact f

#print axioms games
#print axioms factor
#print axioms sampled
#print axioms sharp
end Reentry.Sharp
