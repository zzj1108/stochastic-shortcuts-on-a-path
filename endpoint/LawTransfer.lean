import Windows
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Topology Finset
noncomputable section
namespace PathLaw

theorem one_window {rs : List Branch} {a b e : ℝ} (hp : Partition rs a b)
    (he : 0<e) (dir y t : ℝ) :
    window rs dir y e t=0 ∨ (window rs dir y e t=1 ∧ a<t ∧
      ∃ r ∈ rs, inside r dir y e t) := by
  induction hp with
  | nil => left; simp [window]
  | @cons a b r rs q h rest ih =>
    change ind (inside r dir y e t)+window rs dir y e t=0 ∨
      (ind (inside r dir y e t)+window rs dir y e t=1 ∧ _)
    by_cases v : inside r dir y e t
    · have u := belongs v
      have w : window rs dir y e t=0 :=
        ih.resolve_right (fun k => by linarith [k.2.1,u.2.1])
      exact Or.inr ⟨by simp [ind,v,w],by linarith [u.1],r,by simp,v⟩
    · rw [show ind (inside r dir y e t)=0 by exact if_neg v,zero_add]
      rcases ih with l|⟨l,g,i,j,k⟩
      · exact Or.inl l
      · exact Or.inr ⟨l,by linarith,i,List.mem_cons_of_mem _ j,k⟩

/-- Interior agreement only. No restriction at a jump or on a shrinking
neighborhood of the ends of each branch is needed for weak convergence. -/
def Tracks (rs : List Branch) (u : ℝ) (X : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0<e → ∀ᶠ i in atTop,
    ∀ r ∈ rs, L r+e≤phase u i → phase u i<H r-e → |X i-F r (phase u i)|<e

def rate (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, f i) / (n:ℝ)
def frequency (X : ℕ → ℝ) (y : ℝ) (n : ℕ) := rate (fun i => ind (X i<y)) n

theorem compare_rate {f g : ℕ → ℝ} {a d : ℝ} (ht : Tendsto (rate f) atTop (𝓝 a))
    (h : ∀ᶠ i in atTop, f i≤g i) (hd : d<a) :
    ∀ᶠ n in atTop, d < rate g n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  let c := (∑ i ∈ range M, g i) - ∑ i ∈ range M, f i
  have hl := ht.add ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop c)
  rw [add_zero] at hl
  filter_upwards [hl.eventually_const_lt hd,eventually_ge_atTop M] with n he hn
  refine lt_of_lt_of_le he ?_
  unfold rate
  rw [←add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add,sum_range_add]
  have s : (∑ i ∈ range k, f (M+i))≤∑ i ∈ range k, g (M+i) :=
    sum_le_sum fun i _ => hM _ (by omega)
  unfold c
  linarith only [s]

theorem freq_lower {rs : List Branch} {X : ℕ→ℝ} {u y dir d : ℝ}
    (hp : Partition rs 0 2) (tr : Tracks rs u X) (reg : admissible rs y)
    (hd : dir=1 ∨ dir= -1) (small : d<branchMass rs dir y 0) :
    ∀ᶠ n in atTop, d < frequency (fun i => dir*X i) (dir*y) n := by
  have hf := mass_cont (show dir≠0 by rcases hd with h|h <;> rw [h] <;> norm_num) reg
  have ev := hf.eventually (lt_mem_nhds small)
  obtain ⟨e,he,gt⟩ := ((eventually_mem_nhdsWithin.and (ev.filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Set.Ioi 0 ∧ d<branchMass rs dir y e).exists
  have pos : 0<e := he
  have cnt := window_limit hp le_rfl le_rfl pos.le dir y u
  refine compare_rate (f:=fun i => window rs dir y e (phase u i)) cnt ?_ gt
  filter_upwards [tr e pos] with i hi
  rcases one_window hp pos dir y (phase u i) with h|⟨h,_,r,hr,w⟩
  · rw [h];unfold ind;split <;> norm_num
  · obtain ⟨l,b,c⟩ := belongs w
    have diff := abs_lt.mp (hi r hr l b)
    have hxy : dir*X i<dir*y := by rcases hd with t|t <;> subst dir <;> linarith
    rw [h,ind,if_pos hxy]

theorem tracked_cdf {rs : List Branch} {X : ℕ→ℝ} {u y : ℝ}
    (hp : Partition rs 0 2) (tr : Tracks rs u X) (reg : admissible rs y) :
    Tendsto (frequency X y) atTop (𝓝 (branchMass rs 1 y 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    simpa only [one_mul] using freq_lower hp tr reg (Or.inl rfl) hd
  · intro d hd
    have hsum := total_mass hp reg
    have h := freq_lower hp tr reg (dir:=-1) (d:=1-d) (Or.inr rfl) (by linarith)
    filter_upwards [h,eventually_gt_atTop 0] with n hi hn
    have bound : frequency X y n + frequency (fun i => -1*X i) (-1*y) n ≤ 1 := by
      unfold frequency rate
      rw [←add_div,div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n),←sum_add_distrib]
      calc
        _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
          apply sum_le_sum
          intro i _
          unfold ind
          simp only [neg_one_mul,neg_lt_neg_iff]
          split_ifs <;> linarith
        _ = _ := by simp
    linarith only [hi,bound]

#print axioms tracked_cdf
end PathLaw
