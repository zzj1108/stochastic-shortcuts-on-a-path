import Gradient28
import Quartic28
import Contraction28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}

variable {u v : Trio} {i j k : Fin 3} {r : ℝ}
theorem limit28 (ne : c≠nu28) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a x y z, Canonical p a x y z →
      z-y<y-x ∧ (V*p+lambda26*p^2+mu27*p^3+c*p^4<z-y ↔ c<nu28) := by
  by_contra f
  have e : ∃ᶠ p : ℝ in 𝓝[>] 0, Tiny p ∧ ∃ a x y z, Canonical p a x y z ∧
      ¬(z-y<y-x ∧ (V*p+lambda26*p^2+mu27*p^3+c*p^4<z-y ↔ c<nu28)) := by
    intro h0
    apply f
    filter_upwards [h0,small26] with p hp ht
    exact fun a x y z g=>Classical.byContradiction fun w0=>hp ⟨ht,a,x,y,z,g,w0⟩
  obtain ⟨q,fq,k0⟩:=exists_seq_forall_of_frequently e
  have h0 (i : ℕ):= (k0 i).1
  choose a x y z o h using fun i=>(k0 i).2
  have l:= (tendsto_nhdsWithin_iff.mp fq).1

  have k1:= (gap_limit h0 l o).2
  have r0:=fourth28 h0 l o
  have b0 : ∀ᶠ i in atTop, c<(z i-y i-V*q i-lambda26*(q i)^2-mu27*(q i)^3)/(q i)^4 ↔ c<nu28 := by
    rcases lt_or_gt_of_ne ne with b|b
    · filter_upwards [r0.eventually_const_lt b] with i hi
      exact iff_of_true hi b
    · filter_upwards [r0.eventually_lt_const b] with i hi
      exact iff_of_false (not_lt.mpr hi.le) (not_lt.mpr b.le)
  obtain ⟨i,h1,h2⟩:=(k1.and b0).exists
  apply h i
  rw [lt_div_iff₀ (pow_pos (h0 i).1 4)] at h2
  refine ⟨h1,?_⟩
  rw [←h2]
  constructor <;> intro t <;> linarith only [t]



theorem turn_four28 (h : Four23 u r) : Four23 (flipped u) r := by
  have g (s : ℝ) (l : End23 u s) : End23 (flipped u) (1-s) := by
    obtain ⟨i,rfl|rfl⟩:=l
    · exact ⟨i,Or.inr rfl⟩
    · exact ⟨i,Or.inl rfl⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,f1,f2,f3⟩:=h
  exact ⟨_,_,_,_,g d hd,g c hc,g b hb,g a ha,by linarith,by linarith,by linarith⟩

theorem match_four28 (o : Order3 i j k) (m : Matching v u i j k) (h : Four23 u r) :
    Four23 v r := by
  obtain ⟨e0,e1,e2⟩:=m
  have g (s : ℝ) (l : End23 u s) : End23 v s := by
    obtain ⟨n,b⟩:=l
    rcases cover3 i j k n o with rfl|rfl|rfl
    · exact ⟨0,by rw [e0];exact b⟩
    · exact ⟨1,by rw [e1];exact b⟩
    · exact ⟨2,by rw [e2];exact b⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,f1,f2,f3⟩:=h
  exact ⟨_,_,_,_,g a ha,g b hb,g c hc,g d hd,f1,f2,f3⟩

theorem exact_gap28 (hp : Tiny p) (o : Canonical p a x y z) (m : Represents u a x y z)
    (k0 : z-y<y-x) : Four23 u r ↔ r<z-y := by
  constructor
  · intro h
    by_contra! b
    apply (block26 o b).2
    obtain ⟨i,j,k,d,f|f⟩:=m
    · exact match_four28 d f h
    · exact match_four28 d f (turn_four28 h)
  · intro b
    exact lift26 m (by linarith [spaced26 hp o]) (by linarith) (by linarith)

theorem phase28 (ne : c≠nu28) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ u, Best u p →
      (Four23 u (V*p+lambda26*p^2+mu27*p^3+c*p^4) ↔ c<nu28) := by
  filter_upwards [small26,limit28 ne] with p hp g
  intro u o
  obtain ⟨a,x,y,z,m,k0⟩:=normalize_triple hp o
  obtain ⟨l0,m0⟩:=g a x y z k0
  exact (exact_gap28 hp k0 m l0).trans m0

theorem equality28 :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ u, Best u p →
      ¬Four23 u (V*p+lambda26*p^2+mu27*p^3) := by
  have l : nu28<0:=by linarith [nu_neg28.2]
  filter_upwards [phase28 l.ne'] with p hp
  intro u o
  simpa only [zero_mul,add_zero] using mt (hp u o).mp (not_lt.mpr l.le)

theorem complete28 (c : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ u, Best u p →
      (Four23 u (V*p+lambda26*p^2+c*p^3) ↔ c<mu27) := by
  rcases eq_or_ne c mu27 with rfl|ne
  · filter_upwards [equality28] with p hp
    exact fun u o=>iff_of_false (hp u o) (lt_irrefl _)
  filter_upwards [small26,limit27 ne] with p hp g
  intro u o
  obtain ⟨a,x,y,z,m,k0⟩:=normalize_triple hp o
  obtain ⟨l0,m0⟩:=g a x y z k0
  exact (exact_gap28 hp k0 m l0).trans m0

theorem leaf_limits28 {p a x y z : ℕ→ℝ} (h : ∀ i, Tiny (p i)) (l : Tendsto p atTop (𝓝 0))
    (o : ∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) :
    Tendsto (fun i=>(p i)⁻¹ • (output4 (p i) (a i) (x i) (y i) (z i)-first28))
      atTop (𝓝 next28) := by
  rw [←shift_zero28]
  apply (shift_cont28.continuousAt.tendsto.comp (l.prodMk_nhds (second_limits h l o))).congr'
  refine Eventually.of_forall fun i=>?_
  dsimp only [Function.comp_apply]
  conv_rhs => rw [exact_shift28 (h i) (o i),add_sub_cancel_left,inv_smul_smul₀ (h i).1.ne']

def gapAt28 (p : ℝ) (v : Output4) := V*p+p^2*(v.2.2.2-v.2.2.1)

theorem gap_error28 (p : ℝ) (v w : Output4) :
    |gapAt28 p v-gapAt28 p w|≤2*p^2*‖v-w‖ := by
  have b : |v.2.2.1-w.2.2.1|≤‖v-w‖ ∧ |v.2.2.2-w.2.2.2|≤‖v-w‖ := by
    have l : ‖(v-w).2.2‖≤‖v-w‖ := by
      rw [Prod.norm_def (v-w),Prod.norm_def (v-w).2]
      exact (le_max_right ..).trans (le_max_right ..)
    rw [Prod.norm_def] at l
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using max_le_iff.mp l
  unfold gapAt28
  rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg p)]
  have f : |v.2.2.2-v.2.2.1-(w.2.2.2-w.2.2.1)|≤2*‖v-w‖ := by
    rw [abs_le];constructor <;>linarith only [abs_le.mp b.1,abs_le.mp b.2]
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg p)]

/-- The same polynomial sequence approximates the spacing of every optimizer. -/
theorem recover28 : ∃ K : ℝ, 0<K ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, p*K<1 ∧
    ∀ u, Best u p → ∃ r : ℝ, (∀ s : ℝ, Four23 u s ↔ s<r) ∧
      (∀ n : ℕ, |approxGap28 n p-r|≤2*p^2*(radius28*(p*K)^n)) ∧
      Tendsto (fun n=>approxGap28 n p) atTop (𝓝 r) := by
  obtain ⟨K,hK,f⟩:=geometric28
  refine ⟨K,hK,?_⟩
  filter_upwards [small26, f,limit28 (c:=0) (by linarith [nu_neg28.2])] with p hp g l
  refine ⟨g.1,?_⟩
  intro u o
  obtain ⟨a,x,y,z,m,k0⟩:=normalize_triple hp o
  obtain ⟨bound,lim⟩:=g.2 a x y z k0
  have h : gapAt28 p (output4 p a x y z)=z-y := by
    simp only [gapAt28,output4]
    field_simp [hp.1.ne'];ring
  refine ⟨z-y,fun s=>exact_gap28 hp k0 m (l a x y z k0).1,?_,?_⟩
  · intro n
    rw [←h]
    exact (gap_error28 p (iterate28 n p) _).trans
      (mul_le_mul_of_nonneg_left (bound n) (by positivity))
  · have c0 : Continuous (gapAt28 p) := by unfold gapAt28;fun_prop
    rw [←h]
    exact (c0.tendsto _).comp lim

#print axioms recover28
#print axioms gap_poly28
#print axioms gap_orders28
#print axioms exact_gap28
#print axioms phase28
#print axioms equality28
#print axioms complete28
#print axioms leaf_limits28
end
end LimitPath
