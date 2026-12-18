import StabilityMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon.Split
open Matrix Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c i x y z : V}

def Disagrees (x y : V) := ∃ z ∈ G.N x, s.D z y * s.D x y < 0

theorem axis (h : Moore G 57) (ne : s.D x y ≠ 0) :
    s.Disagrees x y ∨ s.Disagrees y x := by
  by_contra! bad
  have t (u v : V) (p : ¬s.Disagrees u v) : 0 ≤ (G.adjQ*s.D) u v * s.D u v := by
    rw [G.mul_row,sum_mul]
    exact sum_nonneg fun j hj => le_of_not_gt (fun e => p ⟨j,hj,e⟩)
  have w := congrArg (fun M : Matrix V V ℚ => M x y) (s.anticommute h)
  simp only [Matrix.add_apply,Matrix.neg_apply] at w
  have q : (G.adjQ*s.D) y x = -(s.D*G.adjQ) x y := by
    change (G.adjQ*s.D).transpose x y = _
    rw [Matrix.transpose_mul,s.skew,G.adj_symm,neg_mul,Matrix.neg_apply]
  have l := t y x bad.2
  rw [q,s.flip,neg_mul_neg] at l
  nlinarith [t x y bad.1,congrArg (fun u => u * s.D x y) w, sq_pos_of_ne_zero ne]

def side (r a c i : V) : ℕ :=
  ∑ j ∈ ((s.active r).erase c).erase i, ((s.broken r a).erase j).card

theorem side_count (h : Moore G 57) (rt : s.Rooted r)
    (hc : c ∈ s.broken r a) (hi : i ∈ s.broken r a) (ic : i ≠ c) :
    s.side r a c i + (s.broken r a).card =
    ((s.active r).card-2)*(s.broken r a).card+2 := by
  let T := s.broken r a
  let S := ((s.active r).erase c).erase i
  have sub : T ⊆ s.active r := (s.strict_sub h rt a).trans (erase_subset _ _)
  have m : S.filter (fun j=>j ∈ T) = (T.erase c).erase i := by
    ext j
    simp only [S,mem_filter,mem_erase]
    exact ⟨fun t => ⟨t.1.1,t.1.2.1,t.2⟩,fun t=>⟨⟨t.1,t.2.1,sub t.2.2⟩,t.2.2⟩⟩
  have e : (∑ j ∈ S, ((T.erase j).card + if j ∈ T then 1 else 0)) = ∑ _j ∈ S,T.card := by
    refine sum_congr rfl fun j _ => ?_
    by_cases p : j ∈ T
    · rw [if_pos p,card_erase_add_one p]
    · have eq : T.erase j = T := by ext k; simp only [mem_erase];exact and_iff_right_of_imp (by rintro u rfl;exact p u)
      rw [if_neg p,eq,add_zero]
  have iT : i ∈ T.erase c := mem_erase.mpr ⟨ic,hi⟩
  have k := card_erase_add_one iT
  rw [card_erase_of_mem (show c ∈ T from hc)] at k
  have pos := card_pos.mpr (show T.Nonempty from ⟨c,hc⟩)
  have sz : S.card = (s.active r).card-2 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨ic,sub hi⟩),card_erase_of_mem (sub hc)]
    omega
  rw [sum_add_distrib,sum_boole,Nat.cast_id,m,sum_const,smul_eq_mul,sz] at e
  change (∑ j ∈ S,(T.erase j).card)+T.card = _*T.card+2
  omega

theorem half (h : Moore G 57) (rt : s.Rooted r) (_ha : a ∈ s.active r)
    (hy : y ∈ branch G r a) (hc : c ∈ s.broken r a) (hx : x ∈ branch G r c)
    (hi : i ∈ s.broken r a) (hz : z ∈ branch G r i) (zx : z ∈ G.N x) :
    |56*s.D x y - (G.adjQ*s.D) x y - (G.adjQ*s.D) z y| ≤ (s.side r a c i:ℚ)*b := by
  let S := s.active r
  let T := s.broken r a
  have sub : T ⊆ S := (s.strict_sub h rt a).trans (erase_subset _ _)
  have ar := s.active_sub r
  have ic : i ≠ c := by rintro rfl;exact h.branch_free hx hz zx
  have p : i ∈ S.erase c := mem_erase.mpr ⟨ic,sub hi⟩
  have supp (w : V) (ne : s.D w y ≠ 0) : ∃ j ∈ T, w ∈ branch G r j := by
    obtain ⟨j,m,v⟩ := s.first h rt ne
    exact ⟨j,mem_filter.mpr ⟨ar m,y,hy,w,v,ne⟩,v⟩
  let f (j : V) := (G.adjQ*s.D) (partnerIn G r x j) y
  have bound (j : V) (hj : j ∈ S.erase c) :
      |f j| ≤ ((T.erase j).card:ℚ)*b := by
    obtain ⟨jc,jm⟩ := mem_erase.mp hj
    have u := (h.partner_spec (ar (sub hc)) (ar jm) jc.symm hx).1
    have l : (∑ k ∈ T.erase j,s.D (partnerIn G r (partnerIn G r x j) k) y) =
        ∑ k ∈ S.erase j,s.D (partnerIn G r (partnerIn G r x j) k) y := by
      apply sum_subset (erase_subset_erase _ sub)
      intro k hk out
      obtain ⟨n,km⟩ := mem_erase.mp hk
      by_contra nz
      obtain ⟨d,t,v⟩ := supp _ nz
      have eq := h.parent_eq (ar km) (ar (sub t)) (h.partner_spec (ar jm) (ar km) n.symm u).1 v
      exact out (mem_erase.mpr ⟨n,eq.symm ▸ t⟩)
    unfold f
    rw [G.mul_row,h.partner_sum ar jm u (fun w=>s.D w y) (fun w ne=>by
      obtain ⟨d,t,v⟩ := supp w ne
      exact ⟨d,sub t,v⟩),←l]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s:=T.erase j) (fun k _=>s.abs70 h rt (partnerIn G r (partnerIn G r x j) k) y))
  have supp2 (w : V) (ne : (G.adjQ*s.D) w y ≠ 0) : ∃ j ∈ S,w ∈ branch G r j := by
    by_contra bad
    have zero (t : V) : s.D w t = 0 := by
      by_contra n
      exact bad (s.first h rt n)
    exact ne (s.row_zero h zero y)
  have e := congrArg (fun M : Matrix V V ℚ => M x y) (h.on_zero_sum _ (s.zero_sum_D h))
  dsimp only at e
  rw [G.mul_row,h.partner_sum ar (sub hc) hx (fun w=>(G.adjQ*s.D) w y) supp2,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
  have iz := (h.mate (ar (sub hc)) (ar (sub hi)) ic.symm hx).unique
    (h.partner_spec (ar (sub hc)) (ar (sub hi)) ic.symm hx) ⟨hz,zx⟩
  have j : (∑ k ∈ (S.erase c).erase i, f k) =
      56*s.D x y - (G.adjQ*s.D) x y - (G.adjQ*s.D) z y := by
    rw [← e,← sum_erase_add (S.erase c) f p]
    unfold f
    rw [iz,add_sub_cancel_right]
  rw [←j]
  apply (abs_sum_le_sum_abs _ _).trans
  have l := sum_le_sum (s:=(S.erase c).erase i) (fun k hk => bound k (mem_erase.mp hk).2)
  simpa only [←sum_mul,←Nat.cast_sum] using l

theorem opposite_bound (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ s.active r) (hy : y ∈ branch G r a) (opp : s.Disagrees x y) :
    54 ≤ ((s.active r).card-3)*(s.broken r a).card := by
  obtain ⟨z,zx,lt⟩ := opp
  have nx : s.D x y ≠ 0 := by intro e;rw [e,mul_zero] at lt;exact lt_irrefl _ lt
  have nz : s.D z y ≠ 0 := by intro e;rw [e,zero_mul] at lt;exact lt_irrefl _ lt
  obtain ⟨c,ac,hx⟩ := s.first h rt nx
  obtain ⟨i,ai,hz⟩ := s.first h rt nz
  have hc : c ∈ s.broken r a := mem_filter.mpr ⟨s.active_sub r ac,y,hy,x,hx,nx⟩
  have hi : i ∈ s.broken r a := mem_filter.mpr ⟨s.active_sub r ai,y,hy,z,hz,nz⟩
  have ic : i ≠ c := by rintro rfl;exact h.branch_free hx hz zx
  have u := s.half h rt ha hy hc hx hi hz zx
  have v := s.half h rt ha hy hi hz hc hx (G.sym zx)
  have t := s.side_count h rt hc hi ic
  have p := s.side_count h rt hi hc ic.symm
  rw [show s.side r a i c = s.side r a c i by omega] at v
  have l := s.magnitude70 h rt nx
  have m := s.magnitude70 h rt nz
  have pos : (0:ℚ) < b := by exact_mod_cast (show 0 < b by have := s.lo;omega)
  have bound : 56 ≤ s.side r a c i := by
    suffices k : (56:ℚ) ≤ (s.side r a c i:ℚ) by exact_mod_cast k
    apply le_of_mul_le_mul_right _ pos
    rcases mul_neg_iff.mp lt with ⟨q,w⟩|⟨q,w⟩
    · rw [abs_of_neg w] at l
      rw [abs_of_pos q] at m
      linarith [(abs_le.mp u).1,(abs_le.mp v).2]
    · rw [abs_of_pos w] at l
      rw [abs_of_neg q] at m
      linarith [(abs_le.mp u).2,(abs_le.mp v).1]
  have := s.ten h rt
  rw [show (s.active r).card-2=(s.active r).card-3+1 by omega,add_mul,one_mul] at t
  omega

theorem edge_choice (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ s.active r) (hc : c ∈ s.broken r a) :
    54 ≤ ((s.active r).card-3)*(s.broken r a).card ∨
    54 ≤ ((s.active r).card-3)*(s.broken r c).card := by
  have ac := s.neighbor_active h rt hc
  obtain ⟨_,y,hy,x,hx,ne⟩ := mem_filter.mp hc
  exact (s.axis h ne).imp (s.opposite_bound h rt ha hy) (s.opposite_bound h rt ac hx)

theorem thirty_three (h : Moore G 57) (rt : s.Rooted r) :
    33 ≤ s.pairs r := by
  have bd := s.bounds70 h rt
  have t := s.sized
  have lo := s.lo
  by_contra! n
  have two : b=2 := by
    by_contra q
    have l : b=3 := by omega
    subst b
    omega
  obtain ⟨sz,reg⟩ := s.degree32 h rt two (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (s.active r).card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (s.broken r a).card by rw [reg a ha]; decide)
  have p := s.edge_choice h rt ha hc
  rw [sz,reg a ha,reg c (s.neighbor_active h rt hc)] at p
  omega

#print axioms axis
#print axioms half
#print axioms opposite_bound
#print axioms edge_choice
#print axioms thirty_three
end
end Shortcuts.Horizon.Split
