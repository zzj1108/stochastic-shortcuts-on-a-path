import CoverageMain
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
variable {k : ℕ} {R : Large G → Finset (Large G)}
variable (arms : ∀ D ∈ L, ∀ A ∈ R D, Arm107 C x D A)
variable (few : (L.filter fun E => (R E).card + k ≤ 8).card ≤ 9)
variable (br : B ∈ reg132 C x L) (kk : k = 5 ∨ k = 6)
include h s t arms few br kk in
theorem swap137 (th : thick133 C x L k q)  (fb : B ∈ full119 C x L) (ga : Arm107 C x B A)
    (qb : q ∈ block97 x B) (rb : r ∈ block97 x B) (qr : q ≠ r)
    (mate : μ B A q = r)  :
    ∃ f, respects130 C x L B B f ∧ f q = q ∧ f r = r ∧
      ∀ y ∈ block97 x B \ {q,r}, f y = μ B A y := by
  have large : 1 < ((reg132 C x L).filter fun H => q ∈ H.pts).card := by
    unfold thick133 at th
    omega
  obtain ⟨H,m,n⟩ := exists_mem_ne large B
  obtain ⟨hr,qh⟩ := mem_filter.mp m
  obtain ⟨Y,g,ys,facts,yi,fix⟩ := bundle136 h s t arms few br hr n.symm qh th qb rb qr
  have bb := (mem_filter.mp fb).1
  let X := block97 x B \ {q,r}
  have xs : X.card = 6 := by
    unfold X
    rw [card_sdiff (insert_subset qb (singleton_subset_iff.mpr rb)),
      show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B bb)]
    simp [qr]
  have mm := rev132 h s t bb ga br qb
  rw [mate] at mm
  have cl (y : V) (a : y ∈ X) : μ B A y ∈ X := by
    obtain ⟨l,o⟩ := mem_sdiff.mp a
    have rev := rev132 h s t bb ga br l
    refine mem_sdiff.mpr ⟨(mateDir128 h s t bb ga l).atP,fun m => o ?_⟩
    rcases mem_insert.mp m with eq|i
    · rw [eq,mate] at rev
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr rev.symm))
    rw [mem_singleton.mp i,mm] at rev
    exact mem_insert.mpr (Or.inl rev.symm)
  have maps (v : V) (l : v ∈ Y) (y : V) (a : y ∈ X) : g v y ∈ X := by
    obtain ⟨u,i,qf,rf⟩ := facts v l
    obtain ⟨m,o⟩ := mem_sdiff.mp a
    refine mem_sdiff.mpr ⟨u.1 _ m,fun r => o ?_⟩
    rcases mem_insert.mp r with eq|t'
    · exact mem_insert.mpr (Or.inl (i m qb (eq.trans qf.symm)))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (i m rb ((mem_singleton.mp t').trans rf.symm))))
  have orbit (y : V) (a : y ∈ X) : Y.image (fun v => g v y) = X := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun v l => maps v l y a)
    rw [card_image_of_injOn (yi y a),ys,xs]
  have stable (v : V) (l : v ∈ Y) {J : Large G} (j : Arm107 C x B J)
      (m : ∀ y ∈ block97 x B, μ B J (g v y) = g v (μ B J y)) (moved : ∀ z ∈ X, g v z ≠ z) : J = A := by
    obtain ⟨_,_,qf,rf⟩ := facts v l
    have eq : μ B J q = q ∨ μ B J q = r := by
      by_contra! bad
      have a : μ B J q ∈ X := mem_sdiff.mpr ⟨(mateDir128 h s t bb j qb).atP,by simp [bad.1,bad.2]⟩
      have z := m q qb
      rw [qf] at z
      have all' := fix v l _ a z.symm
      obtain ⟨y,yp⟩ := card_pos.mp (show 0 < X.card by omega)
      exact False.elim (by
        have dummy := all' y (mem_sdiff.mp yp).1
        exact moved y yp dummy)
    exact uniq130 h s t bb j ga qb
      ((eq.resolve_left ((mateDir128 h s t bb j qb).diff h s).symm).trans mate.symm)
  have comm (v : V) (l : v ∈ Y) (y : V) (p : y ∈ X) :
      g v (μ B A y) = μ B A (g v y) := by
    obtain ⟨u,_,qf,rf⟩ := facts v l
    obtain ⟨K,k,w⟩ := u.2 A ga
    have a := w q qb
    rw [qf,mate,rf] at a
    have ka := uniq130 h s t bb k ga qb (a.trans mate.symm)
    subst K
    exact (w y (mem_sdiff.mp p).1).symm
  have rev (v : V) (l : v ∈ Y) (y : V) (p : y ∈ X) (n : g v y ≠ y)
      (a : g v (g v y) = y) : g v y = μ B A y := by
    have r := (mem_sdiff.mp p).1
    have u := (facts v l).1
    obtain ⟨J,d⟩ := realize115 h s t bb (mem_filter.mp fb).2 r (u.1 _ r) n.symm
    obtain ⟨K,k,w⟩ := u.2 J d.arm
    have m := w y r
    rw [value128 h s t d,a] at m
    have inv := rev132 h s t bb d.arm br r
    rw [value128 h s t d] at inv
    have eq := uniq130 h s t bb k d.arm (u.1 _ r) (m.trans inv.symm)
    subst K
    have ja := stable v l d.arm w (fun z b' f => n (fix v l z b' f y r))
    subst J
    exact (value128 h s t d).symm
  obtain ⟨v,l,c⟩ := parity129 X Y xs (μ B A) cl
    (fun _ a => rev132 h s t bb ga br (mem_sdiff.mp a).1)
    (fun _ a => (mateDir128 h s t bb ga (mem_sdiff.mp a).1).diff h s)
    g orbit yi (fun v l _ m _ n => (facts v l).2.1 (mem_sdiff.mp m).1 (mem_sdiff.mp n).1)
    comm (fun v l y p e z a => fix v l y p e z (mem_sdiff.mp a).1) rev
  obtain ⟨u,_,qf,rf⟩ := facts v l
  exact ⟨_,comp130 (comp130 u u) u,by simp [qf],by simp [rf],c⟩
def Turns137 (C : Large G) (x : V) (L : Finset (Large G)) (B : Large G) (p : V) :=
  ∀ A, Arm107 C x B A →
    ∃ f, respects130 C x L B B f ∧ f p = p ∧ f (mate128 C x L B A p) = mate128 C x L B A p ∧
      ∀ y ∈ block97 x B, y ≠ p → y ≠ mate128 C x L B A p → f y = mate128 C x L B A y

include h s t arms few br kk in
theorem pivot137 (qb : q ∈ block97 x B) (th : thick133 C x L k q) : Turns137 C x L B q := by
  intro A ga
  have fb := (mem_filter.mp br).1
  have d := mateDir128 h s t (mem_filter.mp fb).1 ga qb
  obtain ⟨f,l,m,n,a⟩ := swap137 h s t arms few br kk th fb ga qb d.atP (d.diff h s) rfl
  exact ⟨f,l,m,n,fun _ u i j => a _ (mem_sdiff.mpr ⟨u,by simp [i,j]⟩)⟩

include h s t br in
theorem spread137 (qp : q ∈ block97 x B) (rp : r ∈ block97 x B) (qr : q ≠ r)
    (tq : Turns137 C x L B q) (tr : Turns137 C x L B r)
    (zp : z ∈ block97 x B) : Turns137 C x L B z := by
  by_cases a : z = q
  · exact a.symm ▸ tq
  by_cases c : z = r
  · exact c.symm ▸ tr
  obtain ⟨bb,ff⟩ := mem_filter.mp (mem_filter.mp br).1
  obtain ⟨N,d⟩ := realize115 h s t bb ff rp zp (Ne.symm c)
  have nr := value128 h s t d
  have nz := rev132 h s t bb d.arm br rp
  rw [nr] at nz
  obtain ⟨f,l,fq,fn,act⟩ := tq N d.arm
  have inv (y : V) (m : y ∈ block97 x B) : f (f y) = y := by
    by_cases i : y = q
    · rw [i,fq,fq]
    by_cases j : y = μ B N q
    · rw [j,fn,fn]
    have e := rev132 h s t bb d.arm br m
    have ny : μ B N y ≠ q := fun u => j (e.symm.trans (congrArg (μ B N) u))
    have ny' : μ B N y ≠ μ B N q := fun u => i
      (e.symm.trans ((congrArg (μ B N) u).trans (rev132 h s t bb d.arm br qp)))
    rw [act _ m i j,act _ (mateDir128 h s t bb d.arm m).atP ny ny',e]
  have fz : f z = r := (act _ zp a (fun i => qr
    ((rev132 h s t bb d.arm br qp).symm.trans ((congrArg (μ B N) i.symm).trans nz)))).trans nz
  intro A ga
  obtain ⟨K,gk,w⟩ := l.2 A ga
  obtain ⟨g,u,gr,gn,move⟩ := tr K gk
  have eq : f (μ B A z) = μ B K r := (w _ zp).symm.trans (congrArg (μ B K) fz)
  refine ⟨_,comp130 (comp130 l u) l,?_,?_,?_⟩
  · change f (g (f z)) = z
    rw [fz,gr,←fz,inv _ zp]
  · change f (g (f (μ B A z))) = μ B A z
    rw [eq,gn,←eq,inv _ (mateDir128 h s t bb ga zp).atP]
  intro y m yz yn
  have a1 : f y ≠ r := fun i => yz ((inv y m).symm.trans
    ((congrArg f (i.trans fz.symm)).trans (inv z zp)))
  have a2 : f y ≠ μ B K r := fun i => yn ((inv y m).symm.trans
    ((congrArg f (i.trans eq.symm)).trans (inv _ (mateDir128 h s t bb ga zp).atP)))
  rw [move _ (l.1 _ m) a1 a2,w _ m,inv _ (mateDir128 h s t bb ga m).atP]
#print axioms pivot137
#print axioms spread137

end Shortcuts.Horizon.Trade
