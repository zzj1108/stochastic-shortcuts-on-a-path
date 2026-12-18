import RouteMain

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Shortcuts.Horizon.Split
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c j k x y : V}

def degF (r a : V) := (s.broken r a).card

/-- High-degree vertices are marked with one. -/
def mark (r a : V) := if s.degF r a = 1 then (0:ℕ) else 1

theorem has_other (p : s.HasReturn r a c) : (s.eligible r a c).Nonempty := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w⟩ := p
  cases w with
  | single t => obtain ⟨_,i,hi,_⟩ := t; exact ⟨i,hi⟩
  | tail _ t => obtain ⟨_,i,hi,_⟩ := t; exact ⟨i,hi⟩

theorem leaf_eq (p : c ∈ s.broken r a) (h : s.degF r a = 1) :
    s.broken r a = {c} := by
  obtain ⟨j,t⟩ := card_eq_one.mp h
  rw [t] at p ⊢
  rw [mem_singleton.mp p]

theorem neighbor_active (h : Moore G 57) (rt : s.Rooted r)
    (p : c ∈ s.broken r a) : c ∈ s.active r := (mem_erase.mp (s.strict_sub h rt a p)).2

theorem no_isolated (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r)
    (p : c ∈ s.broken r a) (ga : s.degF r a = 1) : 2 ≤ s.degF r c := by
  have hc := s.neighbor_active h rt p
  have ac := (mem_erase.mp (s.strict_sub h rt a p)).1
  have t : 1 ≤ s.degF r c := (s.degree_rule h rt hc).1
  by_contra! l
  have ma := s.active_sub r ha
  have mc := s.active_sub r hc
  have u := s.leaf_eq p ga
  have v := s.leaf_eq ((s.reverse_edge ma mc).mp p) (show s.degF r c = 1 by omega)
  rcases s.broken_walk h rt ma mc ac.symm p with w|w
  · obtain ⟨j,hj⟩ := s.has_other w
    simp [eligible,u,v] at hj
    tauto
  · obtain ⟨j,hj⟩ := s.has_other w
    simp [eligible,u,v] at hj
    tauto

theorem mark_sum (h : Moore G 57) (rt : s.Rooted r) :
    ∑ a ∈ s.active r, ∑ c ∈ s.broken r a, s.mark r c =
    ∑ a ∈ s.active r, s.degF r a * s.mark r a := by
  have eq (a : V) (_ha : a ∈ s.active r) :
      (s.active r).filter (fun c => c ∈ s.broken r a) = s.broken r a := by
    ext c
    exact mem_filter.trans (and_iff_right_of_imp (s.neighbor_active h rt))
  have f (a : V) (ha : a ∈ s.active r) :
      (∑ c ∈ s.broken r a, s.mark r c) =
      ∑ c ∈ s.active r, if a ∈ s.broken r c then s.mark r c else 0 := by
    rw [←eq a ha,sum_filter]
    apply sum_congr rfl
    intro c hc
    simp only [s.reverse_edge (s.active_sub r ha) (s.active_sub r hc)]
  rw [sum_congr rfl f,sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [←sum_filter,eq a ha,sum_const,smul_eq_mul]
  rfl

theorem contribution (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r) :
    4+s.degF r a*s.mark r a ≤
    3*s.degF r a + ∑ c ∈ s.broken r a, s.mark r c := by
  have t : 1 ≤ s.degF r a := (s.degree_rule h rt ha).1
  by_cases e : s.degF r a = 1
  · obtain ⟨c,p⟩ := card_pos.mp (show 0 < (s.broken r a).card by exact t)
    have bound := s.no_isolated h rt ha p e
    rw [s.leaf_eq p e,sum_singleton]
    simp [mark,e,show s.degF r c ≠ 1 by omega]
  · rw [mark,if_neg e,mul_one]
    omega

theorem lower (h : Moore G 57) (rt : s.Rooted r) :
    2*(s.active r).card ≤ 3*s.pairs r := by
  have w := sum_le_sum (s := s.active r) (fun _ ha => s.contribution h rt ha)
  rw [sum_add_distrib,sum_add_distrib,s.mark_sum h rt,←mul_sum,
    sum_const,smul_eq_mul] at w
  have t : (∑ a ∈ s.active r, s.degF r a) = 2*s.pairs r := s.double_count h rt
  omega


/-- Local description of a disjoint union of three-vertex paths on active branches. -/
def ThreePaths (r : V) : Prop :=
  ∀ a ∈ s.active r, s.degF r a = 1 ∨
    (s.degF r a = 2 ∧ ∀ c ∈ s.broken r a, s.degF r c = 1)

theorem equality (h : Moore G 57) (rt : s.Rooted r) :
    2*(s.active r).card = 3*s.pairs r ↔ s.ThreePaths r := by
  have w := sum_eq_sum_iff_of_le (s := s.active r) (fun _ ha => s.contribution h rt ha)
  rw [sum_add_distrib,sum_add_distrib,s.mark_sum h rt,←mul_sum,
    sum_const,smul_eq_mul] at w
  have t : (∑ a ∈ s.active r, s.degF r a) = 2*s.pairs r := s.double_count h rt
  rw [←show _ ↔ 2*(s.active r).card = 3*s.pairs r from
    (show (s.active r).card * 4 + (∑ a ∈ s.active r, s.degF r a * s.mark r a) =
      3*(∑ a ∈ s.active r, s.degF r a) + (∑ a ∈ s.active r, s.degF r a * s.mark r a)
      ↔ _ by omega),w]
  constructor
  · intro e a ha
    by_cases z : s.degF r a = 1
    · exact .inl z
    have q := e a ha
    rw [mark,if_neg z,mul_one] at q
    have lo : 1 ≤ s.degF r a := (s.degree_rule h rt ha).1
    have v : ∑ c ∈ s.broken r a, s.mark r c = 0 := by omega
    refine .inr ⟨by omega,?_⟩
    intro c hc
    have p := sum_eq_zero_iff.mp v c hc
    by_contra n
    simp [mark,n] at p
  · intro p a ha
    rcases p a ha with e|⟨e,t⟩
    · obtain ⟨c,w⟩ := card_pos.mp (show 0 < (s.broken r a).card from (s.degree_rule h rt ha).1)
      have bound := s.no_isolated h rt ha w e
      rw [s.leaf_eq w e,sum_singleton]
      simp [mark,e,show s.degF r c ≠ 1 by omega]
    · have v : ∑ c ∈ s.broken r a, s.mark r c = 0 := by
        apply sum_eq_zero
        intro c hc
        simp [mark,t c hc]
      rw [v,mark,e]
      decide

theorem missing_branch (h : Moore G 57) (rt : s.Rooted r) (p : (s.active r).card < 57) :
    (s.active r).card ≤ s.pairs r := by
  have high (a : V) (ha : a ∈ s.active r) : 2 ≤ (s.broken r a).card := by
    obtain ⟨_,_,q⟩ := s.degree_rule h rt ha
    by_contra! n
    rw [show (s.broken r a).card - 1 = 0 by omega,zero_mul] at q
    omega
  have t := sum_le_sum (s := s.active r) high
  rw [sum_const,smul_eq_mul,←ordered,s.double_count h rt] at t
  omega

theorem full_support (h : Moore G 57) (rt : s.Rooted r)
    (p : (s.active r).card = 57) :
    38 ≤ s.pairs r ∧ (s.pairs r = 38 ↔ s.ThreePaths r) := by
  have l := s.lower h rt
  rw [←s.equality h rt]
  omega

#print axioms no_isolated
#print axioms mark_sum
#print axioms contribution
#print axioms lower
#print axioms equality
#print axioms missing_branch
#print axioms full_support


variable {m n u v : V}

theorem only_block (h : Moore G 57) (rt : s.Rooted r)
    (_ha : a ∈ G.N r) (fa : s.broken r a = {c}) (hx : x ∈ branch G r a)
    (p : s.D y x ≠ 0) : y ∈ branch G r c := by
  obtain ⟨l,hl,hy⟩ := s.first h rt p
  have t : l ∈ s.broken r a :=
    mem_filter.mpr ⟨s.active_sub r hl,x,hx,y,hy,p⟩
  rw [fa,mem_singleton] at t
  exact t ▸ hy

theorem leaf_sum (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (hj : j ∈ G.N r) (jc : j ≠ c)
    (fa : s.broken r a = {c}) (hx : x ∈ branch G r a) (hy : y ∈ branch G r j)
    (hm : m ∈ branch G r c) (my : m ∈ G.N y) :
    (G.adjQ*s.D) y x = s.D m x := by
  rw [G.mul_row]
  apply sum_eq_single_of_mem m my
  intro z hz ne
  by_contra p
  exact ne ((h.mate hj hc jc hy).unique ⟨s.only_block h rt ha fa hx p,hz⟩ ⟨hm,my⟩)

theorem leaf_identity (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hj : j ∈ G.N r) (hc : c ∈ G.N r) (hk : k ∈ G.N r)
    (jc : j ≠ c) (ak : a ≠ k)
    (fa : s.broken r a = {c}) (fj : s.broken r j = {k})
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r j)
    (hm : m ∈ branch G r c) (my : m ∈ G.N y) (hn : n ∈ branch G r k) (nx : n ∈ G.N x) :
    s.D x m = -s.D n y := by
  have z : s.D y x = 0 := by
    by_contra p
    exact jc (h.parent_eq hj hc hy (s.only_block h rt ha fa hx p))
  have tr : (s.D * G.adjQ) y x = -(G.adjQ * s.D) x y := by
    have f : (s.D * G.adjQ).transpose = -(G.adjQ * s.D) := by
      rw [Matrix.transpose_mul,G.adj_symm,s.skew,Matrix.mul_neg]
    exact congrArg (fun M : Matrix V V ℚ => M x y) f
  have t := congrArg (fun M : Matrix V V ℚ => M y x) (s.anticommute h)
  simp only [Matrix.add_apply,Matrix.neg_apply,tr,z] at t
  rw [s.leaf_sum h rt ha hc hj jc fa hx hy hm my,
      s.leaf_sum h rt hj hk ha ak fj hy hx hn nx,s.flip x m] at t
  linarith

/-- Identifying each leaf with its common neighbor via its matching,
the two transported equivalence relations agree. -/
theorem common_center (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hj : j ∈ G.N r) (hc : c ∈ G.N r)
    (jc : j ≠ c) (ac : a ≠ c)
    (fa : s.broken r a = {c}) (fj : s.broken r j = {c})
    (hx : x ∈ branch G r a) (hu : u ∈ branch G r a)
    (hy : y ∈ branch G r j) (hv : v ∈ branch G r j)
    (hm : m ∈ branch G r c) (my : m ∈ G.N y) (mu : m ∈ G.N u)
    (hn : n ∈ branch G r c) (nx : n ∈ G.N x) (nv : n ∈ G.N v) :
    u ∈ s.C x ↔ v ∈ s.C y := by
  have t := s.leaf_identity h rt ha hj hc hc jc ac fa fj hx hy hm my hn nx
  have m1 := s.mate_formula h rt ha hc ac hx hm hu (G.sym mu) hn nx
  have m2 := s.mate_formula h rt hc hj jc.symm hn hy hm my hv (G.sym nv)
  unfold D at t
  rw [m1,m2] at t
  simp only [s.C_symm n m] at t
  have pos : (0:ℚ) < b := by
    exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide : 0<2) s.lo)
  split_ifs at t <;> first | linarith | tauto


/-- Arbitrary leaf edges have the same discrepancy matrix up to
independent relabelings of its source and target. -/
theorem leaf_relabel (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hj : j ∈ G.N r) (hc : c ∈ G.N r) (hk : k ∈ G.N r)
    (jc : j ≠ c) (ak : a ≠ k)
    (fa : s.broken r a = {c}) (fj : s.broken r j = {k}) :
    ∃ f : ↥(branch G r a) ≃ ↥(branch G r k),
    ∃ g : ↥(branch G r j) ≃ ↥(branch G r c),
      ∀ x y, s.D x.val (g y).val = s.D y.val (f x).val := by
  obtain ⟨f,p⟩ := h.branch_equiv ha hk ak
  obtain ⟨g,q⟩ := h.branch_equiv hj hc jc
  refine ⟨f,g,?_⟩
  intro x y
  rw [s.leaf_identity h rt ha hj hc hk jc ak fa fj x.property y.property
    (g y).property ((q _ _).mp rfl) (f x).property ((p _ _).mp rfl),s.flip y.val (f x).val,
    neg_neg]

def weightF (r a c : V) : ℕ :=
  ∑ x : ↥(branch G r a), ∑ m : ↥(branch G r c), if s.D x.val m.val = 0 then 0 else 1

theorem leaf_weights (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hj : j ∈ G.N r) (hc : c ∈ G.N r) (hk : k ∈ G.N r)
    (jc : j ≠ c) (ak : a ≠ k)
    (fa : s.broken r a = {c}) (fj : s.broken r j = {k}) :
    s.weightF r a c = s.weightF r j k := by
  obtain ⟨f,g,e⟩ := s.leaf_relabel h rt ha hj hc hk jc ak fa fj
  let M (x : ↥(branch G r a)) (y : ↥(branch G r j)) :=
    if s.D x.val (g y).val = 0 then (0:ℕ) else 1
  calc
    _ = ∑ x, ∑ y, M x y := by
      apply sum_congr rfl
      intro x _
      exact (Equiv.sum_comp g
        (fun m => if s.D x.val m.val = 0 then (0:ℕ) else 1)).symm
    _ = ∑ y, ∑ x, M x y := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      simp only [M,e]
      exact Equiv.sum_comp f (fun n => if s.D y.val n.val = 0 then (0:ℕ) else 1)

theorem rooted_leaf_bound (h : Moore G 57) (T : Refinement G r b) :
    let t := of_root h T
    2*(t.active r).card ≤ 3*t.pairs r ∧
    (2*(t.active r).card = 3*t.pairs r ↔ t.ThreePaths r) ∧
    ((t.active r).card < 57 → (t.active r).card ≤ t.pairs r) ∧
    ((t.active r).card = 57 → 38 ≤ t.pairs r ∧ (t.pairs r = 38 ↔ t.ThreePaths r)) := by
  let t := of_root h T
  have rt := rooted_of_root h T
  exact ⟨t.lower h rt,t.equality h rt,t.missing_branch h rt,t.full_support h rt⟩

#print axioms only_block
#print axioms leaf_sum
#print axioms leaf_identity
#print axioms common_center
#print axioms leaf_relabel
#print axioms leaf_weights
#print axioms rooted_leaf_bound

end
end Shortcuts.Horizon.Split


namespace Shortcuts.Horizon.Split
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c j k x y z m : V}

/-- The leaves adjacent to the specified center. -/
def leafset (r c : V) := (G.N r).filter fun a => s.broken r a = {c}

theorem leaf_data (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.leafset r c) :
    a ∈ G.N r ∧ s.broken r a = {c} ∧ a ≠ c ∧ s.degF r a = 1 ∧ 2 ≤ s.degF r c := by
  obtain ⟨ma,f⟩ := mem_filter.mp ha
  have p : c ∈ s.broken r a := by simp [f]
  have g : s.degF r a = 1 := by simp [degF,f]
  have mc := (mem_filter.mp p).1
  have u := (s.reverse_edge ma mc).mp p
  exact ⟨ma,f,(mem_erase.mp (s.strict_sub h rt a p)).1.symm,g,
    s.no_isolated h rt (s.neighbor_active h rt u) p g⟩

/-- Rows induced on a common center agree entry by entry. -/
theorem common_row (h : Moore G 57) (rt : s.Rooted r)
    (hc : c ∈ G.N r) (ha : a ∈ s.leafset r c) (hj : j ∈ s.leafset r c)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r j)
    (hz : z ∈ branch G r c) (zx : z ∈ G.N x) (zy : z ∈ G.N y)
    (hm : m ∈ branch G r c) : s.D x m = s.D y m := by
  obtain ⟨ma,fa,ac,_⟩ := s.leaf_data h rt ha
  obtain ⟨mj,fj,jc,_⟩ := s.leaf_data h rt hj
  obtain ⟨u,⟨hu,um⟩,_⟩ := h.mate hc ma ac.symm hm
  obtain ⟨v,⟨hv,vm⟩,_⟩ := h.mate hc mj jc.symm hm
  have eq := s.common_center h rt ma mj hc jc ac fa fj hx hu hv hy hm
    (G.sym vm) (G.sym um) hz zx zy
  unfold D
  rw [s.mate_formula h rt ma hc ac hx hm hu um hz zx,
    s.mate_formula h rt mj hc jc hy hm hv vm hz zy]
  simp only [eq,s.C_symm y v]

theorem leaf_limit (h : Moore G 57) (rt : s.Rooted r)
    (hc : c ∈ G.N r) (hk : k ∈ G.N r) (ck : c ≠ k) (hj : j ∈ s.leafset r k) :
    (s.leafset r c).card ≤ s.d - 1 := by
  rcases (s.leafset r c).eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,card_empty]; exact Nat.zero_le _
  obtain ⟨ma,_,ac,_,gc⟩ := s.leaf_data h rt ha
  obtain ⟨mj,fj,_,gj,gk⟩ := s.leaf_data h rt hj
  have jc : j ≠ c := by rintro rfl; omega
  have p : k ∈ s.broken r j := by simp [fj]
  obtain ⟨_,y,hy,w,_,ne⟩ := mem_filter.mp p
  have t : s.D y w ≠ 0 := by rw [s.flip w y]; exact neg_ne_zero.mpr ne
  obtain ⟨n,pos⟩ := s.positive h t
  have hn := s.only_block h rt mj fj hy pos.ne'
  obtain ⟨m,⟨hm,my⟩,_⟩ := h.mate mj hc jc hy
  let T := (branch G r a).filter fun x => s.D x m < 0
  have lift (i : ↥(s.leafset r c)) :
      ∃ v : ↥T, ∃ z ∈ branch G r c, z ∈ G.N v.val ∧
        ∃ u ∈ branch G r i.val, u ∈ G.N n ∧ z ∈ G.N u := by
    obtain ⟨mi,fi,ic,gi,_⟩ := s.leaf_data h rt i.property
    have ik : i.val ≠ k := by intro q; rw [q] at gi; omega
    obtain ⟨u,⟨hu,un⟩,_⟩ := h.mate hk mi ik.symm hn
    obtain ⟨z,⟨hz,zu⟩,_⟩ := h.mate mi hc ic hu
    obtain ⟨v,⟨hv,vz⟩,_⟩ := h.mate hc ma ac.symm hz
    have neg : s.D v m < 0 := by
      rw [s.common_row h rt hc ha i.property hv hu hz (G.sym vz) zu hm,
          s.leaf_identity h rt mi mj hc hk jc ik fi fj hu hy hm my hn (G.sym un)]
      exact neg_neg_of_pos pos
    exact ⟨⟨v,mem_filter.mpr ⟨hv,neg⟩⟩,z,hz,G.sym vz,u,hu,un,zu⟩
  choose f hf using lift
  have inj : Function.Injective f := by
    intro i l eq
    obtain ⟨z,hz,zv,u,hu,un,zu⟩ := hf i
    obtain ⟨q,hq,qv,v,hv,vn,qv'⟩ := hf l
    rw [eq] at zv
    have zq := (h.mate ma hc ac (mem_filter.mp (f l).property).1).unique
      ⟨hz,zv⟩ ⟨hq,qv⟩
    subst q
    have nz : n ≠ z := by rintro rfl; exact ck (h.parent_eq hc hk hz hn)
    have uv := h.only nz un (G.sym zu) vn (G.sym qv')
    subst v
    exact Subtype.ext (h.parent_eq (mem_filter.mp i.property).1 (mem_filter.mp l.property).1 hu hv)
  exact (card_le_card_of_injective inj).trans (s.sign_bound h rt ma m).1

#print axioms leaf_data
#print axioms common_row
#print axioms leaf_limit
end
end Shortcuts.Horizon.Split

