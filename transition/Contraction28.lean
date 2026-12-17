import General28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}


def radius28 := ‖center28‖+1

theorem rad_pos28 : 0<radius28 := by unfold radius28;positivity

theorem bounded28 :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a x y z, Canonical p a x y z →
      ‖output4 p a x y z‖≤radius28 := by
  by_contra f
  have e : ∃ᶠ p : ℝ in 𝓝[>] 0, Tiny p ∧ ∃ a x y z, Canonical p a x y z ∧
      radius28<‖output4 p a x y z‖ := by
    intro h0
    apply f
    filter_upwards [h0,small26] with p hp ht
    exact fun a x y z g=>not_lt.mp fun w0=>hp ⟨ht,a,x,y,z,g,w0⟩
  obtain ⟨q,fq,k0⟩:=exists_seq_forall_of_frequently e
  have h0 (i : ℕ):= (k0 i).1
  choose a x y z o h using fun i=>(k0 i).2
  have l:=(tendsto_nhdsWithin_iff.mp fq).1
  have t0:=(second_limits h0 l o).norm
  have v : ‖center28‖<radius28:=by unfold radius28;linarith
  obtain ⟨i,hi⟩:=(t0.eventually_le_const v).exists
  exact (not_lt.mpr hi) (h i)

abbrev Block28 := ℝ × Output4 × Output4 × Output4

theorem lip28 : ∃ K : ℝ, 0<K ∧ ∀ p : ℝ, 0≤p → p≤1 → ∀ v w : Output4,
    ‖v‖≤2*radius28 → ‖w‖≤2*radius28 →
    ‖map28 p v-map28 p w‖≤(p*K)*‖v-w‖ := by
  obtain ⟨D,cD,rD⟩:=difference28
  let F : Block28→Output4:=fun b=>D (lift28 b.1 b.2.1,lift28 b.1 b.2.2.1,(0,b.2.2.2))
  have cont : Continuous F:=by unfold F lift28;fun_prop
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:Block28) (2*radius28)).exists_bound_of_continuousOn
    cont.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro p hp hp1 v w hv hw
  by_cases e : v=w
  · simp [e]
  let d:=‖v-w‖
  have hd : 0<d:=norm_pos_iff.mpr (sub_ne_zero.mpr e)
  let z:=d⁻¹ • (v-w)
  have nz : ‖z‖=1:=by
    rw [show z=d⁻¹ • (v-w) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have eq : w+d • z=v := by unfold z;rw [smul_inv_smul₀ hd.ne',add_sub_cancel]
  have cap : 1≤2*radius28:=by unfold radius28;linarith [norm_nonneg center28]
  have b : (p,v,w,z) ∈ Metric.closedBall (0:Block28) (2*radius28) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change max ‖p‖ (max ‖v‖ (max ‖w‖ ‖z‖)) ≤ 2*radius28
    rw [Real.norm_eq_abs,abs_of_nonneg hp,nz]
    exact max_le (hp1.trans cap) (max_le hv (max_le hw cap))
  have m : lift28 p v=lift28 p w+(p*d) • ((0,z) : Input5) := by
    rw [←lift_step28,eq]
  have s : map28 p v=map28 p w+(p*d) • F (p,v,w,z) := rD _ _ _ _ m
  rw [s,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp hd.le)]
  exact (mul_le_mul_of_nonneg_left ((hC _ b).trans (le_max_left C 1)) (mul_nonneg hp hd.le)).trans
    (by unfold d; exact le_of_eq (by ring))

theorem geometric28 : ∃ K : ℝ, 0<K ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, p*K<1 ∧
    ∀ a x y z, Canonical p a x y z →
    (∀ n : ℕ, ‖iterate28 n p-output4 p a x y z‖ ≤ radius28*(p*K)^n) ∧
    Tendsto (fun n=>iterate28 n p) atTop (𝓝 (output4 p a x y z)) := by
  obtain ⟨K,hK,f⟩:=lip28
  refine ⟨K,hK,?_⟩
  filter_upwards [small26,bounded28,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0<1/K by positivity))] with p hp b k
  have t : p*K<1:=(lt_div_iff₀ hK).mp k
  have q:=mul_pos hp.1 hK
  refine ⟨t,?_⟩
  intro a x y z o
  let v:=output4 p a x y z
  have hv : ‖v‖≤radius28:=b a x y z o
  have e : map28 p v=v:=fixed28 hp o
  have r0:=rad_pos28
  have g (n : ℕ) : ‖iterate28 n p-v‖≤radius28*(p*K)^n := by
    induction n with
    | zero =>
      rw [show iterate28 0 p=0 from rfl,zero_sub,norm_neg,pow_zero,mul_one]
      exact hv
    | succ n h =>
      have g0 : ‖iterate28 n p‖≤2*radius28:=by
        have s0:=norm_add_le (iterate28 n p-v) v
        rw [sub_add_cancel] at s0
        linarith only [s0,hv,h,mul_le_of_le_one_right r0.le (pow_le_one₀ (n:=n) q.le t.le)]
      have s:=f p hp.1.le (by linarith [hp.small.2]) _ _ g0 (show ‖v‖≤2*radius28 by linarith)
      rw [e] at s
      rw [iterate28_succ,pow_succ]
      exact (s.trans (mul_le_mul_of_nonneg_left h q.le)).trans (by exact le_of_eq (by ring))
  refine ⟨g,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n=>norm_nonneg _) g ?_
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one q.le t).const_mul radius28

#print axioms bounded28
#print axioms lip28
#print axioms geometric28
end
end LimitPath
