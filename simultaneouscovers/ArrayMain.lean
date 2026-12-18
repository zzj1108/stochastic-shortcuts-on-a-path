import EmbeddedMain

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Shortcuts.Horizon.Embedded
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {R S T U : Finset V}
variable {x y z a b : V} {k r : ℕ} {P : Finset (Finset V)}

/-- At most one direct or two-step route inside the row graph. -/
def ThinRows (G : Net V) (R : Finset V) :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → internal G R x y ≤ 1

/-- Every vertex outside the rows reaches every other vertex within two steps. -/
def ShortFromOutside (G : Net V) (R : Finset V) :=
  ∀ a, a ∉ R → ∀ y, a ≠ y → 1 ≤ routes G a y

omit [Fintype V] in
theorem route_symmetry (G : Net V) (x y : V) : routes G x y = routes G y x := by
  have eq : y ∈ G.N x ↔ x ∈ G.N y := ⟨fun t => G.sym t,fun t => G.sym t⟩
  simp only [routes,eq,inter_comm (G.N x) (G.N y)]

omit [Fintype V] in
theorem internal_le (G : Net V) (R : Finset V) (x y : V) :
    internal G R x y ≤ routes G x y := by
  rw [internal,degIn,routes,inter_comm (G.N x) (G.N y)]
  exact Nat.add_le_add_left (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)) _

theorem row_total (size : Fintype.card V = k^2+1) (reg : ∀ x, (G.N x).card = k) (x : V) :
    ∑ y ∈ others x, routes G x y = ∑ _y ∈ others x, (1:ℕ) := by
  have c := card_erase_add_one (mem_univ x)
  rw [card_univ,size] at c
  rw [row]
  simp [reg,others,pow_two,show (univ.erase x).card = k^2 by omega]

theorem outside_exact (size : Fintype.card V = k^2+1) (reg : ∀ x, (G.N x).card = k)
    (c : ShortFromOutside G R) (u : a ∉ R) (n : a ≠ y) : routes G a y = 1 := by
  have l (y : V) (i : y ∈ others a) : 1 ≤ routes G a y := c _ u y (mem_erase.mp i).1.symm
  exact ((sum_eq_sum_iff_of_le l).mp (row_total size reg a).symm y
    (mem_erase.mpr ⟨n.symm,mem_univ _⟩)).symm

/- If x and y have a common neighbor outside the rows, an extra short
route would form a triangle or a quadrangle through that neighbor. -/
omit [Fintype V] in
theorem shared_unique (unique : ∀ z, a ≠ z → routes G a z = 1) (n : x ≠ y)
    (i : a ∈ G.N x) (j : a ∈ G.N y) : routes G x y = 1 := by
  have t : y ∉ G.N x := by
    intro e
    have ax : a ≠ x := by rintro rfl;exact G.loop _ i
    have g := unique _ ax
    rw [routes,if_pos (G.sym i)] at g
    have f := card_pos.mpr (show (G.N a ∩ G.N x).Nonempty from
      ⟨y,mem_inter.mpr ⟨G.sym j,e⟩⟩)
    omega
  rw [routes,if_neg t,zero_add,card_eq_one]
  refine ⟨a,?_⟩
  ext z
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨p,q⟩
    by_contra d
    have g := unique _ (Ne.symm d)
    unfold routes at g
    have one : (G.N a ∩ G.N z).card ≤ 1 := by omega
    exact n (card_le_one.mp one x (mem_inter.mpr ⟨G.sym i,G.sym p⟩)
      y (mem_inter.mpr ⟨G.sym j,G.sym q⟩))
  · rintro rfl; exact ⟨i,j⟩

theorem partial_test (size : Fintype.card V = k^2+1) (reg : ∀ x, (G.N x).card = k)
    (R : Finset V) : Moore G k ↔ ThinRows G R ∧ ShortFromOutside G R := by
  constructor
  · intro h
    exact ⟨fun x _ y _ d => (internal_le G R x y).trans_eq (h.unique x y d),
      fun a _ y d => (h.unique a y d).ge⟩
  rintro ⟨thin,short⟩
  have upper (x y : V) (d : x ≠ y) : routes G x y ≤ 1 := by
    by_cases i : x ∈ R
    case neg => exact (outside_exact size reg short i d).le
    by_cases j : y ∈ R
    case neg => rw [route_symmetry]; exact (outside_exact size reg short j d.symm).le
    by_cases sub : G.N x ∩ G.N y ⊆ R
    · have eq : G.N y ∩ (G.N x ∩ R) = G.N x ∩ G.N y := by
        rw [←inter_assoc,inter_comm (G.N y) (G.N x),inter_eq_left.mpr sub]
      have l := thin x i y j d
      rw [internal,degIn,eq] at l
      exact l
    obtain ⟨a,u,v⟩ := not_subset.mp sub
    exact (shared_unique (fun z n => outside_exact size reg short v n) d
      (mem_inter.mp u).1 (mem_inter.mp u).2).le
  refine ⟨reg,?_⟩
  intro x y d
  have b (z : V) (i : z ∈ others x) : routes G x z ≤ 1 := upper x z (mem_erase.mp i).1.symm
  exact (sum_eq_sum_iff_of_le b).mp (row_total size reg x) y (mem_erase.mpr ⟨d.symm,mem_univ _⟩)

#print axioms shared_unique
#print axioms partial_test

/-- The data in an assembled graph before any local cover or girth tests.
P is the collection of disjoint symbol sets, one for each column. -/
structure ArrayData (G : Net V) (R : Finset V) (P : Finset (Finset V)) (r : ℕ) : Prop where
  pos : 1 ≤ r
  rows : R.card = (r^2+1)^2
  cols : P.card = 2*r+1
  part : ∀ x, x ∉ R → ∃ T ∈ P, x ∈ T
  sep : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → T ⊆ far G U
  reg : ∀ x ∈ R, degIn G R x = r^2-r
  core : ∀ T ∈ P, Core G T r
  short : ∀ T ∈ P, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → internal G T a b = 1
  entry : ∀ T ∈ P, ∀ x ∈ R, x ∉ T ∧ degIn G T x = 1
  pair : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → ∀ a ∈ T, ∀ b ∈ U,
    ∃! x, x ∈ R ∧ x ∈ G.N a ∧ x ∈ G.N b

theorem ArrayData.balance (D : ArrayData G R P r) (t : T ∈ P) (i : a ∈ T) :
    degIn G R a = r^2+1 := by
  obtain ⟨U,u,n⟩ := exists_ne_of_one_lt_card (show 1 < P.card by rw [D.cols];have := D.pos;omega) T
  have one (b : V) (j : b ∈ U) : degIn G (G.N a ∩ R) b = 1 := by
    obtain ⟨x,⟨f,g,l⟩,eq⟩ := D.pair T t U u n.symm a i b j
    rw [degIn,card_eq_one]
    refine ⟨x,?_⟩
    ext y
    rw [mem_inter,mem_inter,mem_singleton]
    exact ⟨fun v => eq y ⟨v.2.2,v.2.1,v.1⟩, by rintro rfl;exact ⟨l,g,f⟩⟩
  calc
    _ = ∑ x ∈ G.N a ∩ R, (1:ℕ) := by simp [degIn]
    _ = ∑ x ∈ G.N a ∩ R, degIn G U x :=
      sum_congr rfl fun x j => (D.entry U u x (mem_inter.mp j).2).2.symm
    _ = ∑ b ∈ U, degIn G (G.N a ∩ R) b := edge_count G _ _
    _ = ∑ _b ∈ U, (1:ℕ) := sum_congr rfl one
    _ = _ := by simp [(D.core U u).size]

theorem ArrayData.sum_parts (D : ArrayData G R P r) (A : Finset V) :
    (A ∩ R).card + ∑ T ∈ P, (A ∩ T).card = A.card := by
  have ind (W : Finset V) : (A ∩ W).card = ∑ x ∈ A, if x ∈ W then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]; congr 1
  simp_rw [ind]
  rw [sum_comm (s:=P),←sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, (1:ℕ) := by
      apply sum_congr rfl
      intro x _
      by_cases j : x ∈ R
      · rw [if_pos j,add_eq_left]
        exact sum_eq_zero fun T t => if_neg (D.entry T t x j).1
      obtain ⟨T,t,i⟩ := D.part x j
      rw [if_neg j,zero_add,sum_eq_single_of_mem T t,if_pos i]
      intro U u n
      exact if_neg (mem_far.mp (D.sep T t U u n.symm i)).1
    _ = _ := by simp

theorem ArrayData.order (D : ArrayData G R P r) :
    Fintype.card V = (r^2+r+1)^2+1 := by
  have f := D.sum_parts univ
  simp only [univ_inter,card_univ,D.rows] at f
  have c : ∑ T ∈ P, T.card = P.card*(r^2+1) := by
    calc
      _ = ∑ _T ∈ P, (r^2+1) := sum_congr rfl fun T t => (D.core T t).size
      _ = _ := by simp
  rw [←f,c,D.cols]
  ring

theorem ArrayData.regular (D : ArrayData G R P r) (x : V) :
    (G.N x).card = r^2+r+1 := by
  have f := D.sum_parts (G.N x)
  change degIn G R x + ∑ T ∈ P, degIn G T x = _ at f
  rw [←f]
  by_cases j : x ∈ R
  · have m : ∑ T ∈ P,degIn G T x = P.card := by
      calc
        _ = ∑ _T ∈ P,(1:ℕ) := sum_congr rfl fun T t => (D.entry T t x j).2
        _ = _ := by simp
    rw [D.reg x j,m,D.cols]
    have le : r ≤ r^2 := by nlinarith [D.pos]
    omega
  obtain ⟨T,t,i⟩ := D.part x j
  rw [D.balance t i,sum_eq_single_of_mem T t,(D.core T t).reg x i]
  · omega
  · intro U u n
    exact (mem_far.mp (D.sep T t U u n.symm i)).2

#print axioms ArrayData.balance
#print axioms ArrayData.order
#print axioms ArrayData.regular

/-- Hit all distinct nonadjacent symbols. -/
def Hits (G : Net V) (R : Finset V) (P : Finset (Finset V)) :=
  ∀ T ∈ P, ∀ x ∈ R, ∀ a ∈ T, a ∈ G.N x → ∀ b ∈ T, a ≠ b → b ∉ G.N a →
    ∃ y ∈ fiber G T b, y ∈ G.N x

/-- Each column projects the row graph locally bijectively onto its complement graph. -/
def Simultaneous (G : Net V) (R : Finset V) (P : Finset (Finset V)) :=
  ∀ T ∈ P, ∀ x ∈ R, ∀ a ∈ T, a ∈ G.N x → ∀ b ∈ T,
    degIn G (fiber G T b) x = if a = b ∨ b ∈ G.N a then 0 else 1

theorem ArrayData.fiber_rows (D : ArrayData G R P r) (t : T ∈ P) (i : b ∈ T) :
    fiber G T b = G.N b ∩ R := by
  ext y
  rw [fiber,mem_sdiff,mem_inter]
  constructor
  · rintro ⟨e,j⟩
    refine ⟨e,?_⟩
    by_contra n
    obtain ⟨U,u,m⟩ := D.part y n
    exact (mem_far_iff.mp (D.sep U u T t (by rintro rfl; exact j m) m)).2 b i e
  exact fun f => ⟨f.1,(D.entry T t y f.2).1⟩

theorem ArrayData.simultaneous (D : ArrayData G R P r) (h : Moore G (r^2+r+1)) :
    Simultaneous G R P := by
  intro T t x j a i e b u
  exact (D.core T t).fiber_matches h i u (mem_sdiff.mpr ⟨G.sym e,(D.entry T t x j).1⟩)

omit [Fintype V] in
theorem Simultaneous.hits (c : Simultaneous G R P) : Hits G R P := by
  intro T t x j a i e b u n v
  have f := c T t x j a i e b u
  rw [if_neg (not_or.mpr ⟨n,v⟩),degIn] at f
  obtain ⟨y,l⟩ := card_pos.mp (show 0 < (G.N x ∩ fiber G T b).card by omega)
  exact ⟨y,(mem_inter.mp l).2,(mem_inter.mp l).1⟩

omit [Fintype V] in
theorem via_short (g : z ∈ G.N a) (t : z ∈ G.N y) : 1 ≤ routes G a y := by
  unfold routes
  have f := card_pos.mpr (show (G.N a ∩ G.N y).Nonempty from ⟨z,mem_inter.mpr ⟨g,t⟩⟩)
  omega

theorem ArrayData.outside (D : ArrayData G R P r) (hit : Hits G R P) :
    ShortFromOutside G R := by
  intro a n y d
  obtain ⟨T,t,i⟩ := D.part a n
  by_cases j : y ∈ R
  · have e := (D.entry T t y j).2
    unfold degIn at e
    obtain ⟨u,v⟩ := card_pos.mp (show 0 < (G.N y ∩ T).card by omega)
    obtain ⟨l,uT⟩ := mem_inter.mp v
    by_cases k : u = a
    · subst u
      rw [routes,if_pos (G.sym l)]
      omega
    by_cases g : a ∈ G.N u
    · exact via_short (G.sym g) l
    obtain ⟨z,m,p⟩ := hit T t y j u uT l a i k g
    exact via_short (mem_sdiff.mp m).1 p
  obtain ⟨U,u,e⟩ := D.part y j
  by_cases k : T = U
  · subst U
    exact (D.short T t a i y e d).symm.le.trans (internal_le G T a y)
  obtain ⟨z,⟨_,f,g⟩,_⟩ := D.pair T t U u k a i y e
  exact via_short f g

theorem ArrayData.hits_iff (D : ArrayData G R P r) :
    Moore G (r^2+r+1) ↔ ThinRows G R ∧ Hits G R P := by
  have p := partial_test D.order D.regular R
  exact ⟨fun h => ⟨(p.mp h).1,(D.simultaneous h).hits⟩,fun f => p.mpr ⟨f.1,D.outside f.2⟩⟩

theorem ArrayData.cover_iff (D : ArrayData G R P r) :
    Moore G (r^2+r+1) ↔ ThinRows G R ∧ Simultaneous G R P := by
  exact ⟨fun h => ⟨(D.hits_iff.mp h).1,D.simultaneous h⟩,fun f => D.hits_iff.mpr ⟨f.1,f.2.hits⟩⟩

theorem ArrayData.agreement (D : ArrayData G R P r) (h : Moore G (r^2+r+1))
    (n : x ≠ y) : internal G R x y = 0 ↔ ∃ T ∈ P, ∃ a ∈ T, a ∈ G.N x ∧ a ∈ G.N y := by
  constructor
  · intro l
    have bad : ¬G.N x ∩ G.N y ⊆ R := by
      intro sub
      have eq : G.N y ∩ (G.N x ∩ R) = G.N x ∩ G.N y := by
        rw [←inter_assoc,inter_comm (G.N y) (G.N x),inter_eq_left.mpr sub]
      rw [internal,degIn,eq] at l
      have f := h.unique x y n
      unfold routes at f
      omega
    obtain ⟨a,i,j⟩ := not_subset.mp bad
    obtain ⟨T,t,m⟩ := D.part a j
    exact ⟨T,t,a,m,mem_inter.mp i⟩
  rintro ⟨T,t,a,m,u,v⟩
  rw [internal,if_neg (show y ∉ G.N x from fun e => h.triangle e u v),zero_add,degIn,card_eq_zero]
  ext z
  rw [iff_false_intro (not_mem_empty z),iff_false]
  intro i
  obtain ⟨g,j⟩ := mem_inter.mp i
  have e := h.only n u v (mem_inter.mp j).1 g
  exact (D.entry T t z (mem_inter.mp j).2).1 (e ▸ m)

#print axioms ArrayData.fiber_rows
#print axioms ArrayData.hits_iff
#print axioms ArrayData.cover_iff
#print axioms ArrayData.agreement

/-- A saturated family supplies all the incidence data, including the uncovered rows. -/
theorem array_from_columns (h : Moore G (r^2+r+1)) (q : Core G S r) (pos : 1 ≤ r)
    (n : (columns G S r).card = 2*r+1) : ArrayData G (near G S) (columns G S r) r := by
  obtain ⟨rows,_,pair⟩ := q.array h
  refine ⟨pos,rows,n,?_,fun _ t _ u d => q.column_away h t u d,?_,
    fun _ t => (q.column_facts h t).1,?_,?_,pair⟩
  · have out : S ∉ companions G S r := by
      intro i
      obtain ⟨x,j⟩ := card_pos.mp (show 0 < S.card by rw [q.size];omega)
      exact (mem_far.mp ((mem_companions.mp i).2 j)).1 j
    rw [columns,card_insert_of_not_mem out] at n
    have c := (q.all_pack h).remainder_card h
    rw [show (companions G S r).card = 2*r by omega] at c
    have empty : remainder G S (companions G S r) = ∅ := card_eq_zero.mp (by omega)
    intro x j
    by_cases i : x ∈ S
    · exact ⟨S,mem_insert_self _ _,i⟩
    have u : x ∈ far G S := by
      have d := q.thin h i
      have m : degIn G S x ≠ 1 := fun a => j (mem_near.mpr ⟨i,a⟩)
      exact mem_far.mpr ⟨i,by omega⟩
    have v : x ∈ (companions G S r).biUnion id := by
      by_contra l
      have z : x ∈ remainder G S (companions G S r) := mem_sdiff.mpr ⟨u,l⟩
      rw [empty] at z
      exact not_mem_empty x z
    obtain ⟨T,t,e⟩ := mem_biUnion.mp v
    exact ⟨T,mem_insert_of_mem t,e⟩
  · intro x i
    have f := (q.second_row h i).2.1
    omega
  · exact fun T t _ i _ j d => (q.column_facts h t).1.complete h i j d.symm
  · intro T t x i
    rw [←(q.column_facts h t).2] at i
    exact mem_near.mp i

theorem array_from_pack57 (h : Moore G 57) (p : Pack G S P 7) (n : P.card = 13) :
    ArrayData G (near G S) (columns G S 7) 7 ∧
    ThinRows G (near G S) ∧ Simultaneous G (near G S) (columns G S 7) := by
  have D := array_from_columns h p.base (by decide) (array57 h p n).1
  exact ⟨D,D.cover_iff.mp h⟩

#print axioms array_from_columns
#print axioms array_from_pack57
end Shortcuts.Horizon.Embedded
