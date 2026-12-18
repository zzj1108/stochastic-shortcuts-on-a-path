import CocliqueMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon.Design
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k t : ℕ} {S C : Finset V} {x y a b z : V}

def Independent (G : Net V) (S : Finset V) := ∀ a ∈ S, (G.N a ∩ S).card = 0
def block (G : Net V) (S : Finset V) (x : V) := G.N x ∩ S
def family (G : Net V) (S : Finset V) (x : V) := insert x (G.N x \ S)
def packing (G : Net V) (S C : Finset V) :=
  (∀ x ∈ C, x ∉ S) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → family G S x ∩ family G S y = ∅

theorem Independent.away (i : Independent G S) (p : a ∈ S) (e : x ∈ G.N a) : x ∉ S :=
  fun q => (not_mem_empty x) (card_eq_zero.mp (i a p) ▸ (mem_inter.mpr ⟨e,q⟩ : x ∈ G.N a ∩ S))

theorem design (h : Moore G k) (i : Independent G S) (p : a ∈ S) (q : b ∈ S) (d : a ≠ b) :
    ∃! x, x ∉ S ∧ a ∈ block G S x ∧ b ∈ block G S x := by
  obtain ⟨x,u,v⟩ := h.via d (fun e => i.away p e q)
  refine ⟨x,⟨i.away p u,mem_inter.mpr ⟨G.sym u,p⟩,mem_inter.mpr ⟨G.sym v,q⟩⟩,?_⟩
  rintro y ⟨_,r,s⟩
  exact h.only d (G.sym (mem_inter.mp r).1) (G.sym (mem_inter.mp s).1) u v

theorem simple (h : Moore G k) (size : 2 ≤ (block G S x).card)
    (e : block G S x = block G S y) : x = y := by
  obtain ⟨a,p,b,q,d⟩ := one_lt_card.mp size
  have f := (mem_inter.mp p).1
  have g := (mem_inter.mp q).1
  rw [e] at p q
  exact h.only d (G.sym f) (G.sym g) (G.sym (mem_inter.mp p).1) (G.sym (mem_inter.mp q).1)

theorem mem_family (u : x ∉ S) :
    z ∈ family G S x ↔ z ∉ S ∧ (z = x ∨ z ∈ G.N x) := by
  simp only [family,mem_insert,mem_sdiff]
  constructor
  · rintro (rfl|⟨e,q⟩)
    · exact ⟨u,.inl rfl⟩
    · exact ⟨q,.inr e⟩
  · rintro ⟨q,d|e⟩
    · exact .inl d
    · exact .inr ⟨e,q⟩

theorem card_family (h : Moore G k) (sz : (block G S x).card = t) :
    (family G S x).card + t = k + 1 := by
  have a := card_sdiff_add_card_inter (G.N x) S
  unfold block at sz
  rw [h.deg,sz] at a
  unfold family
  rw [card_insert_of_not_mem (fun j => G.loop _ (mem_sdiff.mp j).1)]
  omega

theorem sym_family (u : x ∉ S) (v : y ∉ S) :
    x ∈ family G S y ↔ y ∈ family G S x := by
  rw [mem_family v,mem_family u]
  exact ⟨fun g => ⟨v,g.2.imp Eq.symm (fun e => G.sym e)⟩,
    fun g => ⟨u,g.2.imp Eq.symm (fun e => G.sym e)⟩⟩

theorem parallel (h : Moore G k) (i : Independent G S) (u : x ∉ S) (p : a ∈ S) :
    ∃! z, z ∈ family G S x ∧ a ∈ block G S z := by
  by_cases e : a ∈ G.N x
  · refine ⟨x,⟨mem_insert_self _ _,mem_inter.mpr ⟨e,p⟩⟩,?_⟩
    rintro z ⟨f,g⟩
    exact ((mem_family u).mp f).2.resolve_right
      (fun w => h.triangle e w (G.sym (mem_inter.mp g).1))
  have n : x ≠ a := by rintro rfl; exact u p
  obtain ⟨z,f,g⟩ := h.via n e
  refine ⟨z,⟨(mem_family u).mpr ⟨i.away p g,.inr f⟩,mem_inter.mpr ⟨G.sym g,p⟩⟩,?_⟩
  rintro y ⟨v,w⟩
  have ay := (mem_inter.mp w).1
  exact h.only n (((mem_family u).mp v).2.resolve_left (fun r => e (r ▸ ay))) (G.sym ay) f g

theorem touches (h : Moore G k) (u : x ∉ S) (v : y ∉ S) (e : y ∈ G.N x) :
    family G S x ∩ family G S y = {x,y} := by
  ext z
  rw [mem_inter,mem_family u,mem_family v,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨_,a|a⟩,⟨_,b|b⟩⟩
    · exact .inl a
    · exact .inl a
    · exact .inr b
    · exact (h.triangle e a b).elim
  · rintro (rfl|rfl)
    · exact ⟨⟨u,.inl rfl⟩,⟨u,.inr (G.sym e)⟩⟩
    · exact ⟨⟨v,.inr e⟩,⟨v,.inl rfl⟩⟩

theorem nonadjacent (h : Moore G k) (u : x ∉ S) (v : y ∉ S) (n : x ≠ y) (e : y ∉ G.N x) :
    (family G S x ∩ family G S y).card + (block G S x ∩ block G S y).card = 1 := by
  have a : family G S x ∩ family G S y = (G.N x ∩ G.N y) \ S := by
    ext z
    rw [mem_inter,mem_family u,mem_family v,mem_sdiff,mem_inter]
    have d : x ∉ G.N y := fun g => e (G.sym g)
    constructor
    · rintro ⟨⟨j,r|r⟩,⟨_,s|s⟩⟩
      · exact (n (r.symm.trans s)).elim
      · exact (d (r ▸ s)).elim
      · exact (e (s ▸ r)).elim
      · exact ⟨⟨r,s⟩,j⟩
    · rintro ⟨⟨r,s⟩,j⟩
      exact ⟨⟨j,.inr r⟩,⟨j,.inr s⟩⟩
  have b : block G S x ∩ block G S y = (G.N x ∩ G.N y) ∩ S := by
    ext z; simp only [block,mem_inter]; tauto
  rw [a,b,card_sdiff_add_card_inter]
  simpa [routes,e] using h.unique x y n

theorem disjoint_iff (h : Moore G k) (u : x ∉ S) (v : y ∉ S) (n : x ≠ y) :
    family G S x ∩ family G S y = ∅ ↔ (block G S x ∩ block G S y).card = 1 := by
  by_cases e : y ∈ G.N x
  · have b : block G S x ∩ block G S y = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro z i
      obtain ⟨a,b⟩ := mem_inter.mp i
      exact h.triangle e (mem_inter.mp a).1 (mem_inter.mp b).1
    simp [touches h u v e,b]
  · rw [←card_eq_zero]
    have := nonadjacent h u v n e
    omega

theorem pencil (h : Moore G k) (i : Independent G S) (p : a ∈ S) :
    packing G S (G.N a) ∧ ∀ z, z ∉ S → ∃! x, x ∈ G.N a ∧ z ∈ family G S x := by
  have u : ∀ x ∈ G.N a, x ∉ S := fun _ e => i.away p e
  constructor
  · refine ⟨u,?_⟩
    intro x f y g d
    have n : y ∉ G.N x := fun e => h.triangle e (G.sym f) (G.sym g)
    have b : 0 < (block G S x ∩ block G S y).card := card_pos.mpr
      ⟨a,mem_inter.mpr ⟨mem_inter.mpr ⟨G.sym f,p⟩,mem_inter.mpr ⟨G.sym g,p⟩⟩⟩
    have t := nonadjacent h (u _ f) (u _ g) d n
    rw [←card_eq_zero]
    omega
  intro z v
  obtain ⟨x,⟨f,g⟩,r⟩ := parallel h i v p
  have w := G.sym (mem_inter.mp g).1
  refine ⟨x,⟨w,(sym_family v (u _ w)).mpr f⟩,?_⟩
  rintro y ⟨s,t⟩
  exact r y ⟨(sym_family v (u _ s)).mp t,mem_inter.mpr ⟨G.sym s,p⟩⟩

#print axioms design
#print axioms simple
#print axioms card_family
#print axioms parallel
#print axioms touches
#print axioms nonadjacent
#print axioms disjoint_iff
#print axioms pencil

def freq (G : Net V) (C : Finset V) (a : V) := (G.N a ∩ C).card
def footprint (G : Net V) (S C : Finset V) := C.biUnion (block G S)
def common (G : Net V) (S C : Finset V) := ∃ a ∈ S, C ⊆ G.N a

theorem transpose (G : Net V) (C D : Finset V) :
    ∑ a ∈ D, freq G C a = ∑ x ∈ C, (D ∩ G.N x).card := by
  have g (a : V) : freq G C a = ∑ x ∈ C, if a ∈ G.N x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    unfold freq
    congr 1
    ext x
    rw [mem_inter,mem_filter,and_comm]
    exact and_congr_right fun _ => ⟨fun h => G.sym h,fun h => G.sym h⟩
  simp_rw [g]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_boole,Nat.cast_id]
  congr 1

theorem limit (h : Moore G k) (n : x ≠ y) :
    (block G S x ∩ G.N y).card ≤ 1 := by
  rw [card_le_one]
  intro a p b q
  obtain ⟨u,v⟩ := mem_inter.mp p
  obtain ⟨w,z⟩ := mem_inter.mp q
  exact h.only n (mem_inter.mp u).1 v (mem_inter.mp w).1 z

theorem meet_iff (h : Moore G k) (u : x ∉ S) (v : y ∉ S) (n : x ≠ y) :
    (block G S x ∩ G.N y).card = 1 ↔ family G S x ∩ family G S y = ∅ := by
  rw [disjoint_iff h u v n]
  have b : block G S x ∩ G.N y = block G S x ∩ block G S y := by
    ext a; simp only [block,mem_inter]; tauto
  rw [b]

theorem row57 (h : Moore G 57) (off : ∀ x ∈ C, x ∉ S) (c : C.card = 57)
    (xC : x ∈ C) (b : (block G S x).card = 8) :
    (∑ a ∈ block G S x, freq G C a) = 64 ↔
      ∀ y ∈ C, x ≠ y → family G S x ∩ family G S y = ∅ := by
  have diag : block G S x ∩ G.N x = block G S x :=
    inter_eq_left.mpr inter_subset_left
  have bound (y : V) (_ : y ∈ C) :
      (block G S x ∩ G.N y).card ≤ (if y=x then 8 else 1) := by
    by_cases d : y=x
    · subst y; simp [diag,b]
    · rw [if_neg d]; exact limit h (Ne.symm d)
  have val : (∑ y ∈ C, if y=x then 8 else 1 : ℕ) = 64 := by
    calc
      _ = ∑ y ∈ C, ((if y=x then 7 else 0) + 1 : ℕ) := by
        apply sum_congr rfl; intro y _; split <;> rfl
      _ = 64 := by simp [sum_add_distrib,xC,c]
  rw [transpose,←val,sum_eq_sum_iff_of_le bound]
  constructor
  · intro f y p n
    apply (meet_iff h (off x xC) (off y p) n).mp
    simpa only [if_neg n.symm] using f y p
  · intro f y p
    by_cases d : y=x
    · subst y; simp [diag,b]
    · rw [if_neg d]; exact (meet_iff h (off x xC) (off y p) (Ne.symm d)).mpr (f y p (Ne.symm d))

theorem local_bound (h : Moore G k) (pack : packing G S C) (q : ¬common G S C)
    (uniform : ∀ x ∈ C, (block G S x).card = t) (aS : a ∈ S) :
    freq G C a ≤ t := by
  have n : ¬ C ⊆ G.N a := fun r => q ⟨a,aS,r⟩
  obtain ⟨x,p,d⟩ := not_subset.mp n
  have ex (y : V) (hy : y ∈ G.N a ∩ C) :
      ∃ b ∈ block G S x, b ∈ G.N y := by
    obtain ⟨e,w⟩ := mem_inter.mp hy
    have s : x ≠ y := by rintro rfl; exact d e
    have r := (meet_iff h (pack.1 x p) (pack.1 y w) s).mpr (pack.2 x p y w s)
    obtain ⟨b,j⟩ := card_pos.mp (show 0 < (block G S x ∩ G.N y).card by omega)
    exact ⟨b,mem_inter.mp j⟩
  choose f i j using ex
  rw [←uniform x p]
  apply card_le_card_of_injOn (fun y => if w : y ∈ G.N a ∩ C then f y w else a)
  · intro y hy; simp only [SetLike.mem_coe,dif_pos hy]; exact i y hy
  · intro y hy z hz eq
    change y ∈ G.N a ∩ C at hy
    change z ∈ G.N a ∩ C at hz
    simp only [dif_pos hy,dif_pos hz] at eq
    have ne : a ≠ f y hy := by
      intro e
      have r := G.sym (mem_inter.mp (i y hy)).1
      exact d (e.symm ▸ r)
    apply h.only ne (mem_inter.mp hy).1 (G.sym (j y hy)) (mem_inter.mp hz).1
    rw [eq]
    exact G.sym (j z hz)

theorem tight (h : Moore G 57) (pack : packing G S C) (q : ¬common G S C)
    (c : C.card = 57) (uniform : ∀ x ∈ C, (block G S x).card = 8) :
    ∀ a ∈ footprint G S C, freq G C a = 8 := by
  intro a i
  obtain ⟨x,p,r⟩ := mem_biUnion.mp i
  have val := (row57 h pack.1 c p (uniform x p)).mpr (pack.2 x p)
  have bound (b : V) (v : b ∈ block G S x) : freq G C b ≤ 8 :=
    local_bound h pack q uniform (mem_inter.mp v).2
  have rhs : (∑ _b ∈ block G S x, 8 : ℕ) = 64 := by simp [uniform x p]
  exact (sum_eq_sum_iff_of_le bound).mp (val.trans rhs.symm) a r

theorem footprint_size (h : Moore G 57) (pack : packing G S C) (q : ¬common G S C)
    (c : C.card = 57) (uniform : ∀ x ∈ C, (block G S x).card = 8) :
    (footprint G S C).card = 57 := by
  have t := transpose G C (footprint G S C)
  have eq (x : V) (p : x ∈ C) : footprint G S C ∩ G.N x = block G S x := by
    ext a
    constructor
    · intro i
      obtain ⟨u,v⟩ := mem_inter.mp i
      obtain ⟨y,_,r⟩ := mem_biUnion.mp u
      exact mem_inter.mpr ⟨v,(mem_inter.mp r).2⟩
    · intro i
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,p,i⟩,(mem_inter.mp i).1⟩
  have r (x : V) (p : x ∈ C) : (footprint G S C ∩ G.N x).card = 8 := by rw [eq x p,uniform x p]
  rw [sum_congr rfl (tight h pack q c uniform),sum_congr rfl r] at t
  simp [c] at t
  omega

#print axioms transpose
#print axioms row57
#print axioms local_bound
#print axioms tight
#print axioms footprint_size

theorem foot_sub (G : Net V) (S C : Finset V) : footprint G S C ⊆ S := by
  intro a i
  obtain ⟨x,_,p⟩ := mem_biUnion.mp i
  exact (mem_inter.mp p).2

theorem swap (h : Moore G 57) (i : Independent G S) (pack : packing G S C) :
    Independent G ((S \ footprint G S C) ∪ C) := by
  have cross {a x : V} (v : a ∈ S \ footprint G S C) (w : x ∈ C) (e : x ∈ G.N a) : False :=
    (mem_sdiff.mp v).2 (mem_biUnion.mpr
      ⟨x,w,mem_inter.mpr ⟨G.sym e,(mem_sdiff.mp v).1⟩⟩)
  intro x p
  rw [card_eq_zero]
  apply eq_empty_iff_forall_not_mem.mpr
  intro y q
  obtain ⟨e,r⟩ := mem_inter.mp q
  rcases mem_union.mp p with a|a <;> rcases mem_union.mp r with b|b
  · exact i.away (mem_sdiff.mp a).1 e (mem_sdiff.mp b).1
  · exact cross a b e
  · exact cross b a (G.sym e)
  · have n : x ≠ y := by rintro rfl; exact G.loop _ e
    have u := pack.2 x a y b n
    rw [touches h (pack.1 x a) (pack.1 y b) e] at u
    simp at u

theorem plane (h : Moore G 57) (pack : packing G S C) (q : ¬common G S C)
    (c : C.card = 57) (uniform : ∀ x ∈ C, (block G S x).card = 8)
    (p : a ∈ footprint G S C) (r : b ∈ footprint G S C) (d : a ≠ b) :
    (G.N b ∩ (G.N a ∩ C)).card = 1 := by
  let U := footprint G S C
  have ct : (G.N a ∩ C).card = 8 := tight h pack q c uniform _ p
  have eq (x : V) (w : x ∈ G.N a ∩ C) :
      (U.erase a ∩ G.N x).card = 7 := by
    obtain ⟨j,t⟩ := mem_inter.mp w
    have m : U.erase a ∩ G.N x = (block G S x).erase a := by
      ext z
      rw [mem_inter,mem_erase,mem_erase]
      exact ⟨fun z' => ⟨z'.1.1,mem_inter.mpr ⟨z'.2,foot_sub _ _ _ z'.1.2⟩⟩,
        fun z' => ⟨⟨z'.1,mem_biUnion.mpr ⟨x,t,z'.2⟩⟩,(mem_inter.mp z'.2).1⟩⟩
    have J : a ∈ block G S x := mem_inter.mpr ⟨G.sym j,foot_sub _ _ _ p⟩
    rw [m,card_erase_of_mem J,uniform x t]
  have upper (z : V) (w : z ∈ U.erase a) : freq G (G.N a ∩ C) z ≤ 1 := by
    rw [freq,card_le_one]
    intro x hx y hy
    obtain ⟨i,j⟩ := mem_inter.mp hx
    obtain ⟨l,m⟩ := mem_inter.mp hy
    exact h.only (mem_erase.mp w).1 i (mem_inter.mp j).1 l (mem_inter.mp m).1
  have tot := transpose G (G.N a ∩ C) (U.erase a)
  have cardU : U.card = 57 := footprint_size h pack q c uniform
  rw [sum_congr rfl eq] at tot
  have tt : ∑ z ∈ U.erase a, freq G (G.N a ∩ C) z = ∑ _z ∈ U.erase a, 1 := by
    rw [tot]
    simp [ct,card_erase_of_mem (show a ∈ U from p),cardU]
  exact (sum_eq_sum_iff_of_le upper).mp tt b (mem_erase.mpr ⟨d.symm,r⟩)

variable [Fintype V] [Nonempty V]

theorem exchange_iff (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (off : ∀ x ∈ C, x ∉ S) (c : C.card = 57) :
    (packing G S C ∧ ¬common G S C) ↔
      ∃ T, Independent G T ∧ T.card = 400 ∧ T \ S = C ∧ (T ∩ S).card = 343 := by
  have uniform : ∀ x ∈ C, (block G S x).card = 8 := fun x j => h.coclique400 i sz x (off x j)
  constructor
  · rintro ⟨pack,q⟩
    let A := S \ footprint G S C
    have n : A.card = 343 := by
      unfold A
      rw [card_sdiff (foot_sub G S C),sz,footprint_size h pack q c uniform]
    have a : (A ∪ C) ∩ S = A := by
      ext x
      rw [mem_inter,mem_union]
      exact ⟨fun u => u.1.resolve_right (fun j => off x j u.2),
        fun j => ⟨.inl j,(mem_sdiff.mp j).1⟩⟩
    have b : (A ∪ C) \ S = C := by
      ext x
      rw [mem_sdiff,mem_union]
      exact ⟨fun u => u.1.resolve_left (fun j => u.2 (mem_sdiff.mp j).1),
        fun j => ⟨.inr j,off x j⟩⟩
    refine ⟨A ∪ C,swap h i pack,?_,b,by rw [a,n]⟩
    have g := card_sdiff_add_card_inter (A ∪ C) S
    rw [b,a,n,c] at g
    omega
  · rintro ⟨T,j,t,rfl,_⟩
    have f (a : V) (u : a ∈ S) : G.N a ∩ (T \ S) = G.N a ∩ T := by
      ext x
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,i.away u z.1⟩⟩
    have g (a : V) (u : a ∈ S) (v : a ∉ T) : freq G (T \ S) a = 8 := by
      rw [freq,f a u,h.coclique400 j t a v]
    constructor
    · refine ⟨off,?_⟩
      intro x p
      apply (row57 h off c p (uniform x p)).mp
      have k' (a : V) (w : a ∈ block G S x) : freq G (T \ S) a = 8 :=
        g a (mem_inter.mp w).2 (j.away (mem_sdiff.mp p).1 (mem_inter.mp w).1)
      rw [sum_congr rfl k']
      simp [uniform x p]
    · rintro ⟨a,u,v⟩
      have b : freq G (T \ S) a = 57 := by rw [freq,inter_eq_right.mpr v,c]
      by_cases w : a ∈ T
      · rw [freq,f a u,j a w] at b
        contradiction
      · rw [g a u w] at b
        contradiction

#print axioms swap
#print axioms plane
#print axioms exchange_iff

/-- The exchange above has minimum possible positive size. -/
theorem overlap_bound (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    {T : Finset V} (j : Independent G T) (ts : T.card = 400) (d : T ≠ S) :
    (T ∩ S).card ≤ 343 := by
  have ns : ¬ T ⊆ S := fun z => d (eq_of_subset_of_card_le z (by omega))
  obtain ⟨x,u,v⟩ := not_subset.mp ns
  have f : (block G S x).card = 8 := h.coclique400 i sz x v
  have g (a : V) (p : a ∈ block G S x) : freq G (T \ S) a = 8 := by
    obtain ⟨w,r⟩ := mem_inter.mp p
    have eq : G.N a ∩ (T \ S) = G.N a ∩ T := by
      ext y
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,i.away r z.1⟩⟩
    rw [freq,eq,h.coclique400 j ts a (j.away u w)]
  have bound (y : V) (_ : y ∈ T \ S) :
      (block G S x ∩ G.N y).card ≤ ((if y=x then 7 else 0) + 1) := by
    by_cases e : y=x
    · subst y
      have diag : block G S x ∩ G.N x = block G S x := inter_eq_left.mpr inter_subset_left
      simp [diag,f]
    · simpa [e] using (limit (S:=S) h (Ne.symm e))
  have m := sum_le_sum bound
  rw [←transpose,sum_congr rfl g] at m
  have p : x ∈ T \ S := mem_sdiff.mpr ⟨u,v⟩
  simp [sum_add_distrib,p,f] at m
  have := card_sdiff_add_card_inter T S
  omega

#print axioms overlap_bound
end Shortcuts.Horizon.Design
