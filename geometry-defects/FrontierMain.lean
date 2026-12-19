import SummitMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
local notation "μ" => mate128 C x L
theorem poorBound151 {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (D : Finset β) (R : α → β → Prop) [∀ i j, Decidable (R i j)]
    (one : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (D.filter fun l => R i l ∧ R j l).card ≤ 1)
    (_dual : ∀ l ∈ D, ∀ k ∈ D, l ≠ k → (P.filter fun i => R i l ∧ R i k).card ≤ 1) :
    (D.card ≤ 28 → (∀ i ∈ P, 7 ≤ (D.filter fun l => R i l).card) → P.card ≤ 8) := by
    intro sz low
    by_contra! n
    obtain ⟨Q,sub,c⟩ := exists_subset_card_eq (show 9 ≤ P.card by omega)
    have a := collisions131 Q D R (fun i m j l => one i (sub m) j (sub l))
    have b := sum_le_sum (s := Q) fun i m => low i (sub m)
    rw [sum_const,smul_eq_mul,degreeSum131 Q D R,c] at b
    rw [c] at a
    have k (u : ℕ) : 4*u ≤ 6 + u*(u-1) := by
      by_cases z : u < 4
      · interval_cases u <;> decide
      have := Nat.mul_le_mul_left (u-1) (show 4 ≤ u by omega)
      rw [Nat.mul_comm (u-1) u] at this
      omega
    have y := sum_le_sum (s := D) fun l _ => k (Q.filter fun i => R i l).card
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
    omega
local notation "W" => reg132 C x L
include h s t in
theorem regular151 (sz : 29 ≤ (full119 C x L).card) :
    (full119 C x L).card ≤ (W).card + 4 := by
  let P := poor132 C x L
  let F := full119 C x L
  have pf : P ⊆ G.N x := filter_subset _ _
  have fl : F ⊆ L := filter_subset _ _
  obtain ⟨a,d⟩ := linear132 h s t P (L \ F) pf sdiff_subset
  have small : P.card ≤ 8 := (poorBound151 P (L \ F) (fun i l => i ∈ l.pts) a d)
    (by rw [card_sdiff fl,t];change 29 ≤ F.card at sz;omega) (fun _ m => (mem_filter.mp m).2)
  let D := F \ W
  have df : D ⊆ F := sdiff_subset
  have two (B : Large G) (m : B ∈ D) :
      2 ≤ (P.filter fun p => p ∈ B.pts).card := by
    obtain ⟨l,o⟩ := mem_sdiff.mp m
    exact Nat.lt_of_not_ge (fun i => o (mem_filter.mpr ⟨l,i⟩))
  -- Distinct exceptional full lines cannot share a poor point.
  have one (p : V) (m : p ∈ P) : (D.filter fun B => p ∈ B.pts).card ≤ 1 := by
    have l := pencil101 h s t (pf m)
    have b : 7 ≤ (bad128 C x L p).card := (mem_filter.mp m).2
    have sub : (D.filter fun B => p ∈ B.pts) ∪ bad128 C x L p ⊆ L.filter fun B => p ∈ B.pts := by
      intro B k
      rcases mem_union.mp k with u|u
      · exact mem_filter.mpr ⟨fl (df (mem_filter.mp u).1),(mem_filter.mp u).2⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩
    have z := card_le_card sub
    have dis : Disjoint (D.filter fun B => p ∈ B.pts) (bad128 C x L p) := disjoint_left.mpr (fun _ i j =>
      (mem_sdiff.mp (mem_filter.mp j).1).2 (df (mem_filter.mp i).1))
    rw [card_union_of_disjoint dis,l] at z
    omega
  have u := sum_le_sum two
  have v := sum_le_sum one
  rw [sum_const,smul_eq_mul,←degreeSum131 P D (fun p B => p ∈ B.pts)] at u
  rw [sum_const,smul_eq_mul] at v
  have k := u.trans v
  have eq : D.card = F.card - (W).card := card_sdiff (show W ⊆ F from filter_subset _ _)
  change F.card ≤ (W).card + 4
  omega

include h s t in
theorem loss151 (f : Large G → Finset (Large G)) (arms : ∀ B ∈ L, ∀ A ∈ f B, Arm107 C x B A)
    (big : 342 ≤ ∑ B ∈ L, (f B).card) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ 7*k ≤ (W).card + 5 ∧ (W).Nonempty ∧
      (L.filter fun E => (f E).card + k ≤ 8).card ≤ 11 := by
  let F := full119 C x L
  have fl : F ⊆ L := filter_subset _ _
  have bound (B : Large G) (m : B ∈ L) :
      (f B).card ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
    have o : C ∉ f B := fun i => (arms B m C i).ne rfl
    have a := edge96 h (s.tight B m) L (insert C (f B)) s.tight (by
      intro A u
      rcases mem_insert.mp u with rfl|l
      · exact (sym B A).trans (s.tight B m)
      exact (arms B m A l).step)
    rw [card_insert_of_not_mem o] at a
    split
    · omega
    next n =>
      have r : ¬Full115 C x B := fun i => n (mem_filter.mpr ⟨m,i⟩)
      have i : (f B).card ≠ 6 := fun e => r (gap124 h _ (s.out B m) (s.tight B m) s.mem e (arms B m))
      have j : (f B).card ≠ 7 := fun e => r ⟨f B,e,arms B m⟩
      omega
  have a := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,sum_boole,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr fl] at a
  have lo : 29 ≤ F.card := by omega
  have reg : F.card ≤ (W).card+4 := regular151 h s t lo
  have pos : (W).Nonempty := card_pos.mp (by omega)
  by_cases c : F.card ≤ 34
  · let D := L.filter fun E => (f E).card+4 ≤ 8
    have u (B : Large G) (m : B ∈ L) :
        (f B).card + 1*(if B ∈ D then 1 else 0) ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
      split
      next i => have := (mem_filter.mp i).2; omega
      simpa using bound B m
    have v := sum_le_sum u
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,←mul_sum,sum_boole,
      sum_boole,Nat.cast_id,Nat.cast_id,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr fl,inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
    exact ⟨4,.inl rfl,by omega,pos,show D.card ≤ 11 by omega⟩
  by_cases c : F.card ≤ 39
  · let D := L.filter fun E => (f E).card+5 ≤ 8
    have u (B : Large G) (m : B ∈ L) :
        (f B).card + 2*(if B ∈ D then 1 else 0) ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
      split
      next i => have := (mem_filter.mp i).2; omega
      simpa using bound B m
    have v := sum_le_sum u
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,←mul_sum,sum_boole,
      sum_boole,Nat.cast_id,Nat.cast_id,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr fl,inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
    exact ⟨5,.inr (.inl rfl),by omega,pos,show D.card ≤ 11 by omega⟩
  have more : F.card ≤ (W).card+2 := regular132 h s t (by change 33 ≤ F.card; omega)
  let D := L.filter fun E => (f E).card+6 ≤ 8
  have u (B : Large G) (m : B ∈ L) :
      (f B).card + 5*(if B ∈ D then 1 else 0) ≤ 7 := by
    have := bound B m
    split
    next i => have := (mem_filter.mp i).2; omega
    split at this <;> omega
  have v := sum_le_sum u
  rw [sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,
      inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
  exact ⟨6,.inr (.inr rfl),by omega,pos,show D.card ≤ 11 by omega⟩

include h s t in
theorem ceiling151 (f : Large G → Finset (Large G)) (arms : ∀ B ∈ L, ∀ A ∈ f B, Arm107 C x B A) :
    (∑ B ∈ L, (f B).card) ≤ 341 := by
  classical
  by_contra! o
  obtain ⟨k,kk,sz,⟨B,br⟩,few⟩ := loss151 h s t f arms o
  obtain ⟨i,bi,j,bj,ij,ti,tj⟩ := pivots150 h s t br k kk sz
  have turn (p : V) (m : p ∈ block97 x B) := spread137 h s t br bi bj ij
    (pivot150 h s t arms few br kk bi ti) (pivot150 h s t arms few br kk bj tj) m
  have fb := (mem_filter.mp br).1
  obtain ⟨bb,ff⟩ := mem_filter.mp fb
  let S := block97 x B
  have sz : S.card = 8 := h.coclique400 B.ind B.sz x (s.out B bb)
  obtain ⟨R,c,a⟩ := ff
  obtain ⟨A,ma⟩ := card_pos.mp (show 0 < R.card by omega)
  have ga := a A ma
  let m := μ B A
  have mp (u : V) (l : u ∈ S) : m u ∈ S := (mateDir128 h s t bb ga l).atP
  have mn (u : V) (l : u ∈ S) : u ≠ m u := (mateDir128 h s t bb ga l).diff h s
  have mm (u : V) (l : u ∈ S) : m (m u) = u := rev132 h s t bb ga br l
  obtain ⟨u,up⟩ := card_pos.mp (show 0 < S.card by omega)
  have pair : ({u,m u} : Finset V) ⊆ S := insert_subset up (singleton_subset_iff.mpr (mp _ up))
  obtain ⟨v,v'⟩ := card_pos.mp (show 0 < (S \ {u,m u}).card by
    rw [card_sdiff pair,sz];simp [mn _ up])
  obtain ⟨vp,vo⟩ := mem_sdiff.mp v'
  have vu : v ≠ u := fun i => vo (mem_insert.mpr (Or.inl i))
  have vm : v ≠ m u := fun i => vo (mem_insert.mpr (Or.inr (mem_singleton.mpr i)))
  obtain ⟨J,d⟩ := realize115 h s t bb ⟨R,c,a⟩ up vp vu.symm
  have gj := d.arm
  let n := μ B J
  have np (u : V) (l : u ∈ S) : n u ∈ S := (mateDir128 h s t bb gj l).atP
  have nn (u : V) (l : u ∈ S) : n (n u) = u := rev132 h s t bb gj br l
  have nu : n u = v := value128 h s t d
  have diff (y : V) (p : y ∈ S) : n y ≠ m y := by
    intro eq
    have ja := uniq130 h s t bb gj ga p eq
    exact vm (nu.symm.trans (congrArg (fun K => μ B K u) ja))
  let w := n (m u)
  have wp := np _ (mp _ up)
  have wu : w ≠ u := fun e => diff _ (mp _ up) (e.trans (mm _ up).symm)
  have wmu : w ≠ m u := ((mateDir128 h s t bb gj (mp _ up)).diff h s).symm
  have wv : w ≠ v := by
    intro l
    have h1 : n (m u) = n u := l.trans nu.symm
    exact mn u up ((nn _ up).symm.trans ((congrArg n h1.symm).trans (nn _ (mp _ up))))
  let P : Finset V := {u,m u,v,m v,w,m w}
  have low : P.card ≤ 6 := by
    unfold P
    apply (card_insert_le _ _).trans
    have b1 := card_insert_le (m u) ({v,m v,w,m w} : Finset V)
    have b2 := card_insert_le v ({m v,w,m w} : Finset V)
    have b3 := card_insert_le (m v) ({w,m w} : Finset V)
    have b4 := card_insert_le w ({m w} : Finset V)
    rw [card_singleton] at b4
    omega
  obtain ⟨z,zp,zo⟩ : ∃ z ∈ S, z ∉ P := by
    by_contra! bad
    have sub : S ⊆ P := fun z l => bad z l
    have := card_le_card sub
    omega
  have out (y : V) (_l : y ∈ S) (a : y ∈ P) (b : m y ∈ P) : y ≠ z ∧ y ≠ m z :=
    ⟨fun e => zo (e ▸ a),fun e => zo (((congrArg m e).trans (mm _ zp)) ▸ b)⟩
  obtain ⟨f,hf,fz,_,act⟩ := turn _ zp A ga
  have fu : f u = m u := by
    have c := out u up (by simp [P]) (by simp [P])
    exact act _ up c.1 c.2
  have fv : f v = m v := by
    have c := out v vp (by simp [P]) (by simp [P])
    exact act _ vp c.1 c.2
  have fm : f (m u) = m (m u) := by
    have c := out (m u) (mp _ up) (by simp [P]) (by rw [mm _ up]; simp [P])
    exact act _ (mp _ up) c.1 c.2
  have fw : f w = m w := by
    have c := out w wp (by simp [P]) (by simp [P])
    exact act _ wp c.1 c.2
  obtain ⟨K,gk,kf⟩ := hf.2 J gj
  have edge : μ B K (m u) = m v := fu ▸ ((kf _ up).trans ((congrArg f nu).trans fv))
  have target : w = m v := by
    by_contra l
    obtain ⟨g,hg,gw,_,act'⟩ := turn _ wp A ga
    have gu : g u = m u := act' _ up wu.symm (fun i => wmu
      ((mm _ wp).symm.trans (congrArg m i.symm)))
    have gv : g v = m v := act' _ vp wv.symm (fun i => l
      ((mm _ wp).symm.trans (congrArg m i.symm)))
    have gm : g (m u) = m (m u) := act' _ (mp _ up) wmu.symm (fun i =>
      wu ((mm _ wp).symm.trans ((congrArg m i.symm).trans (mm _ up))))
    obtain ⟨M,gm',kg⟩ := hg.2 J gj
    have edge' : μ B M (m u) = m v := gu ▸ ((kg _ up).trans ((congrArg g nu).trans gv))
    have eq := uniq130 h s t bb gk gm' (mp _ up) (edge.trans edge'.symm)
    subst M
    have i := kf _ (mp _ up)
    have j := kg _ (mp _ up)
    rw [fm] at i
    rw [gm] at j
    exact mn _ wp (gw.symm.trans ((j.symm.trans i).trans fw))
  have kj := uniq130 h s t bb gk gj (mp _ up) (edge.trans target.symm)
  subst K
  have fixed : n z = f (n z) := by
    have i := kf _ zp
    rw [fz] at i
    exact i
  have nz : n z ≠ z := ((mateDir128 h s t bb gj zp).diff h s).symm
  exact mn _ (np _ zp) (fixed.trans (act _ (np _ zp) nz (diff _ zp)))


theorem radius151 (h : Moore G 57) (M : Finset (Large G)) (r : RadiusTwo C M)
    (sz : (neighbors100 C M).card = 57) : M.card ≤ 399 := by
  classical
  let L := neighbors100 C M
  let f := fun B : Large G => M.filter (fun A => C ≠ A ∧ dist B A = 57)
  have a : ∀ B ∈ L, dist C B = 57 := fun _ p => (mem_filter.mp p).2
  have sub : M ⊆ ({C} ∪ L) ∪ L.biUnion f := by
    intro A m
    by_cases q : A=C
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr q))
    rcases (r A m).resolve_left q with i|⟨B,u,v,w⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,i⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨u,v⟩,mem_filter.mpr ⟨m,Ne.symm q,w⟩⟩)
  have bound : (L.biUnion f).card ≤ 341 := by
    by_cases u : (L.biUnion f).Nonempty
    · obtain ⟨A,m⟩ := u
      obtain ⟨B,b,l⟩ := mem_biUnion.mp m
      obtain ⟨n,ab⟩ := (mem_filter.mp l).2
      obtain ⟨y,p⟩ := card_pos.mp (show 0 < (pin C B A).card by rw [single84 h (a B b) ab n];decide)
      have fam : Family97 C y L := ⟨(mem_inter.mp p).1,a,fun D d => allDelete95 h (a B b) ab n p (a D d)⟩
      exact card_biUnion_le.trans (ceiling151 h fam sz f fun _ d _ e =>
        recover120 h fam sz d (mem_filter.mp e).2.2 (mem_filter.mp e).2.1)
    rw [not_nonempty_iff_eq_empty.mp u,card_empty];omega
  have a1 := card_le_card sub
  have a2 := card_union_le ({C} ∪ L) (L.biUnion f)
  have a3 := card_union_le {C} L
  rw [card_singleton] at a3
  change L.card = 57 at sz
  omega
#print axioms loss151
#print axioms ceiling151
#print axioms radius151


end Shortcuts.Horizon.Trade
