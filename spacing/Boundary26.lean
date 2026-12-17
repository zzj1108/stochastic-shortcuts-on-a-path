import Correction26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


theorem small26 : ∀ᶠ p : ℝ in 𝓝[>] 0, Tiny p := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/10000000000000000 by norm_num))] with p h0 h1
  exact ⟨h0,le_of_lt h1⟩

def lambda26 := cz-cy

theorem lambda_neg26 : lambda26<0 := by
  have q : 7/5<Real.sqrt 2:=by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  unfold lambda26 cz cy
  linarith only [q]

theorem gap26_limit (ne : c≠lambda26) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a x y z, Canonical p a x y z →
      z-y<y-x ∧ (V*p+c*p^2<z-y ↔ c<lambda26) := by
  by_contra f
  have e : ∃ᶠ p : ℝ in 𝓝[>] 0, Tiny p ∧ ∃ a x y z, Canonical p a x y z ∧
      ¬(z-y<y-x ∧ (V*p+c*p^2<z-y ↔ c<lambda26)) := by
    intro h0
    apply f
    filter_upwards [h0,small26] with p hp ht
    exact fun a x y z g=>Classical.byContradiction fun w0=>hp ⟨ht,a,x,y,z,g,w0⟩
  obtain ⟨q,fq,k0⟩:=exists_seq_forall_of_frequently e
  have h0 (i : ℕ):= (k0 i).1
  choose a x y z o h using fun i=>(k0 i).2
  have l:= (tendsto_nhdsWithin_iff.mp fq).1
  have t0:=second_limits h0 l o
  have k1:= (gap_limit h0 l o).2
  have cv : Continuous (fun v : Output4 => v.2.2.2-v.2.2.1):=by fun_prop
  have r0 : Tendsto (fun i=>(z i-y i-V*q i)/(q i)^2) atTop (𝓝 lambda26) := by
    apply (cv.continuousAt.tendsto.comp t0).congr'
    exact Eventually.of_forall fun i=>by simp only [Function.comp_apply,output4];ring
  have b0 : ∀ᶠ i in atTop, c<(z i-y i-V*q i)/(q i)^2 ↔ c<lambda26 := by
    rcases lt_or_gt_of_ne ne with b|b
    · filter_upwards [r0.eventually_const_lt b] with i hi
      exact iff_of_true hi b
    · filter_upwards [r0.eventually_lt_const b] with i hi
      exact iff_of_false (not_lt.mpr hi.le) (not_lt.mpr b.le)
  obtain ⟨i,h1,h2⟩:=(k1.and b0).exists
  apply h i
  rw [lt_div_iff₀ (pow_pos (h0 i).1 2)] at h2
  refine ⟨h1,?_⟩
  rw [←h2]
  constructor <;> intro t <;> linarith only [t]

theorem spaced26 (hp : Tiny p) (h0 : Canonical p a x y z) : y-x<x-a := by
  linarith only [abs_le.mp h0.short,abs_le.mp h0.left,abs_le.mp h0.middle,
    hp.width_le,hp.offset,basic,hp.small.2]

theorem lift26 (h0 : Represents u a x y z) (l : a+r<x) (m : x+r<y) (n : y+r<z) :
    Four23 u r := by
  obtain ⟨i,j,k,_,⟨e0,e1,e2⟩|⟨e0,e1,e2⟩⟩:=h0
  · refine ⟨a,x,y,z,⟨i,Or.inl ?_⟩,⟨i,Or.inr ?_⟩,⟨j,Or.inr ?_⟩,⟨k,Or.inr ?_⟩,l,m,n⟩ <;>
      simp only [←e0,←e1,←e2,triple0,triple1,triple2]
  · simp only [flipped,flipEdge,triple0,triple1,triple2,Prod.mk.injEq] at e0 e1 e2
    refine ⟨1-z,1-y,1-x,1-a,⟨k,Or.inl ?_⟩,⟨j,Or.inl ?_⟩,⟨i,Or.inl ?_⟩,⟨i,Or.inr ?_⟩,
      ?_,?_,?_⟩ <;> linarith

theorem block26 (h0 : Canonical p a x y z) (g : z-y≤r) : triple a x y z∈Cap24 r := by
  obtain ⟨_,l,m,n,_⟩:=h0.inside
  have b : 0≤r:=by linarith
  refine ⟨h0.best.1,slabs24 l.le m.le ?_⟩
  rintro _ ⟨i,rfl|rfl⟩
  · exact Or.inl ⟨le_rfl,le_add_of_nonneg_right b⟩
  · have f : i=0 ∨ i=1 ∨ i=2:=by omega
    rcases f with rfl|rfl|rfl <;> simp only [triple0,triple1,triple2,Slab23] <;>
      first | (right;left;constructor <;> linarith) | (right;right;constructor <;> linarith)

theorem phase26 (ne : c≠lambda26) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (∀ u, Best u p → Four23 u (V*p+c*p^2)) ↔ c<lambda26 := by
  filter_upwards [small26,gap26_limit ne] with p hp g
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

#print axioms gap26_limit
#print axioms phase26
end
end LimitPath
