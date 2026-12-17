import Coefficient27
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def eval27 (u : ℝ × Output4) := num27 u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2/diag

theorem third27 {p a x y z : ℕ→ℝ} (h : ∀ i, Tiny (p i)) (l : Tendsto p atTop (𝓝 0))
    (o : ∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) :
    Tendsto (fun i=>(z i-y i-V*p i-lambda26*(p i)^2)/(p i)^3) atTop (𝓝 mu27) := by
  have t0:=l.prodMk_nhds (second_limits h l o)
  have f : Continuous eval27:=by
    unfold eval27 num27
    fun_prop
  rw [←at_zero27]
  apply (f.continuousAt.tendsto.comp t0).congr'
  exact Eventually.of_forall fun i=>(quotient27 (h i) (o i)).symm

theorem limit27 (ne : c≠mu27) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a x y z, Canonical p a x y z →
      z-y<y-x ∧ (V*p+lambda26*p^2+c*p^3<z-y ↔ c<mu27) := by
  by_contra f
  have e : ∃ᶠ p : ℝ in 𝓝[>] 0, Tiny p ∧ ∃ a x y z, Canonical p a x y z ∧
      ¬(z-y<y-x ∧ (V*p+lambda26*p^2+c*p^3<z-y ↔ c<mu27)) := by
    intro h0
    apply f
    filter_upwards [h0,small26] with p hp ht
    exact fun a x y z g=>Classical.byContradiction fun w0=>hp ⟨ht,a,x,y,z,g,w0⟩
  obtain ⟨q,fq,k0⟩:=exists_seq_forall_of_frequently e
  have h0 (i : ℕ):= (k0 i).1
  choose a x y z o h using fun i=>(k0 i).2
  have l:= (tendsto_nhdsWithin_iff.mp fq).1

  have k1:= (gap_limit h0 l o).2
  have r0:=third27 h0 l o
  have b0 : ∀ᶠ i in atTop, c<(z i-y i-V*q i-lambda26*(q i)^2)/(q i)^3 ↔ c<mu27 := by
    rcases lt_or_gt_of_ne ne with b|b
    · filter_upwards [r0.eventually_const_lt b] with i hi
      exact iff_of_true hi b
    · filter_upwards [r0.eventually_lt_const b] with i hi
      exact iff_of_false (not_lt.mpr hi.le) (not_lt.mpr b.le)
  obtain ⟨i,h1,h2⟩:=(k1.and b0).exists
  apply h i
  rw [lt_div_iff₀ (pow_pos (h0 i).1 3)] at h2
  refine ⟨h1,?_⟩
  rw [←h2]
  constructor <;> intro t <;> linarith only [t]


theorem phase27 (ne : c≠mu27) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (∀ u, Best u p → Four23 u (V*p+lambda26*p^2+c*p^3)) ↔ c<mu27 := by
  filter_upwards [small26,limit27 ne] with p hp g
  constructor
  · intro h0
    obtain ⟨u,o⟩:=best_exists 3 p
    obtain ⟨a,x,y,z,_,k0⟩:=normalize_triple hp o
    apply (g a x y z k0).2.mp
    by_contra! f
    exact (block26 k0 f).2 (h0 _ k0.best)
  · intro h0 u o
    obtain ⟨a,x,y,z,m,k0⟩:=normalize_triple hp o
    obtain ⟨l0,m0⟩:=g a x y z k0
    have d0:=m0.mpr h0
    exact lift26 m (by linarith [spaced26 hp k0]) (by linarith) (by linarith)


theorem equality27 :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ u, Best u p → Four23 u (V*p+lambda26*p^2) := by
  have k0 : 0<mu27:=by linarith [mu_pos27.1]
  filter_upwards [phase27 k0.ne] with p hp
  simpa only [zero_mul,add_zero] using hp.mpr k0

theorem complete27 (c : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (∀ u, Best u p → Four23 u (V*p+c*p^2)) ↔ c≤lambda26 := by
  rcases eq_or_ne c lambda26 with rfl|e
  · filter_upwards [equality27] with p hp
    exact iff_of_true hp le_rfl
  filter_upwards [phase26 e] with p hp
  exact hp.trans (lt_iff_le_and_ne.trans (and_iff_left e))

#print axioms third27
#print axioms phase27
#print axioms equality27
#print axioms complete27
end
end LimitPath
