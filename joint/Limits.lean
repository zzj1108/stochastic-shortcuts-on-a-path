import Optimum
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {k : ℕ} {n : ℕ → ℕ} {v : ∀ j, Plan (n j) k}
  {q ε : ℕ → ℝ} {p : ℝ} {u : Layout k}

theorem along {w : ℕ → Layout k} (hw : Tendsto w atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun j=>energy (w j) (q j)) atTop (𝓝 (energy u p)) := by
  have a : Continuous (fun z : Layout k × ℝ=>energy z.1 z.2) :=
    cont_energy continuous_fst continuous_snd
  exact (a.tendsto _).comp (hw.prodMk_nhds hq)

theorem vanish {b : ℕ→ℝ} {d : ℝ} (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 d)) :
    Tendsto (fun j=>b j/(n j:ℝ)) atTop (𝓝 0) :=
  hb.div_atTop (tendsto_natCast_atTop_atTop.comp hn)

theorem cost_limit (hn : Tendsto n atTop atTop) (hp : ∀ j, Prob (q j))
    (hq : Tendsto q atTop (𝓝 p)) (hu : Tendsto (fun j=>draw (v j)) atTop (𝓝 u)) :
    Tendsto (fun j=>value (v j) (q j)) atTop (𝓝 (energy u p)) := by
  have a := along hu hq
  have b := vanish hn (tendsto_const_nhds (x:=(1:ℝ)))
  have c := (tendsto_const_nhds (x:=(k:ℝ))).mul hq
  have l := a.sub b
  have r := (a.add b).add (c.mul b)
  rw [sub_zero] at l
  rw [add_zero,mul_zero,add_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l r ?_ ?_
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact sub_le_iff_le_add.mpr (grid_lower _ hj (hp j))
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact grid_upper _ hj (hp j)

theorem cluster (hn : Tendsto n atTop atTop) (hp : ∀ j, Prob (q j))
    (hq : Tendsto q atTop (𝓝 p)) (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ j, Near (v j) (q j) (ε j))
    (hu : Tendsto (fun j=>draw (v j)) atTop (𝓝 u)) : Best u p := by
  refine ⟨(compact_box k).isClosed.mem_of_tendsto hu (Eventually.of_forall
    fun j=>drawn (hv j).1),?_⟩
  intro w hw
  have m := along (tendsto_const_nhds (x:=w)) hq
  have d := vanish hn ((tendsto_const_nhds (x:=(2:ℝ))).add
    (((tendsto_const_nhds (x:=(k:ℝ))).mul hq).mul (tendsto_const_nhds (x:=(4*(k:ℝ)+5)))))
  have r := (m.add d).add he
  rw [add_zero,add_zero] at r
  apply le_of_tendsto_of_tendsto (along hu hq) r
  filter_upwards [hn.eventually (eventually_ge_atTop (2*k+1))] with j hj
  exact near_bound (Nat.le_mul_self _) hj (hp j) (hv j) hw

theorem subsequence (hn : Tendsto n atTop atTop) (hp : ∀ j, Prob (q j))
    (hq : Tendsto q atTop (𝓝 p)) (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ j, Near (v j) (q j) (ε j)) :
    ∃ u : Layout k, Best u p ∧ ∃ φ : ℕ→ℕ, StrictMono φ ∧
      Tendsto (fun j=>draw (v (φ j))) atTop (𝓝 u) := by
  obtain ⟨u,_,φ,hφ,hl⟩ := (compact_box k).tendsto_subseq (x:=fun j=>draw (v j))
    (fun j=>drawn (hv j).1)
  have t := hφ.tendsto_atTop
  exact ⟨u,cluster (n:=n ∘ φ) (v:=fun j=>v (φ j)) (hn.comp t) (fun j=>hp (φ j))
    (hq.comp t) (he.comp t) (fun j=>hv (φ j)) hl,φ,hφ,hl⟩

theorem optimum_limit (hn : Tendsto n atTop atTop) (hp : Prob p)
    (hv : ∀ j, Near (v j) p 0) (hu : Best u p) :
    Tendsto (fun j=>value (v j) p) atTop (𝓝 (energy u p)) := by
  have a := tendsto_const_nhds (x:=energy u p) (f:=atTop (α:=ℕ))
  have b := a.sub (vanish hn (tendsto_const_nhds (x:=(1:ℝ))))
  have c := a.add (vanish hn (tendsto_const_nhds (x:=(1+(k:ℝ)*p*(4*k+5)))))
  rw [sub_zero] at b
  rw [add_zero] at c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b c ?_ ?_
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact sub_le_iff_le_add.mpr ((hu.2 _ (drawn (hv j).1)).trans (grid_lower _ hj hp))
  · filter_upwards [hn.eventually (eventually_ge_atTop (2*k+1))] with j hj
    simpa only [add_zero] using comparison (Nat.le_mul_self k) hj hp (hv j) hu.1
#print axioms cost_limit
#print axioms cluster
#print axioms subsequence
#print axioms optimum_limit
end
end LimitPath
