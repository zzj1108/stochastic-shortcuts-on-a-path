import FaultMain

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Shortcuts.Horizon.EdgeGrid
open Finset

variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ}
variable {x y a b c d p q : V}

def arm (G : Net V) (x y : V) := (G.N x).erase y

/-- The two root vertices lie in each other's neighborhoods. -/
def inside (G : Net V) (x y p : V) : Prop :=
  p ∉ G.N x ∧ p ∉ G.N y

def headAt (G : Net V) (x y p a : V) : Prop :=
  a ∈ arm G x y ∧ a ∈ G.N p

def cell (G : Net V) (x y a b p : V) : Prop :=
  inside G x y p ∧ headAt G x y p a ∧ headAt G y x p b

theorem arm_size (h : Moore G k) (e : y ∈ G.N x) :
    (arm G x y).card = k - 1 := by
  rw [arm, card_erase_of_mem e, h.deg]

omit [DecidableEq V] in
theorem inside.swap (t : inside G x y p) : inside G y x p := ⟨t.2,t.1⟩

theorem cell.swap (t : cell G x y a b p) : cell G y x b a p :=
  ⟨t.1.swap,t.2.2,t.2.1⟩

theorem coordinate (h : Moore G k) (e : y ∈ G.N x) (t : inside G x y p) :
    ∃! a, headAt G x y p a := by
  have n : x ≠ p := by rintro rfl; exact t.2 (G.sym e)
  obtain ⟨a,i,j⟩ := h.via n t.1
  have v : a ≠ y := by rintro rfl; exact t.2 (G.sym j)
  exact ⟨a,⟨mem_erase.mpr ⟨v,i⟩, j⟩, fun _ u =>
    h.only n (mem_erase.mp u.1).2 u.2 i j⟩

theorem pair_to_cell (h : Moore G k) (e : y ∈ G.N x)
    (i : a ∈ arm G x y) (j : b ∈ arm G y x) :
    ∃! p, cell G x y a b p := by
  obtain ⟨na,u⟩ := mem_erase.mp i
  obtain ⟨nb,v⟩ := mem_erase.mp j
  have ab : a ≠ b := by rintro rfl; exact h.triangle e u v
  obtain ⟨p,r,s,_⟩ := h.turn e u na v nb
  have t : inside G x y p := ⟨fun z => h.triangle u z r,fun z => h.triangle v z s⟩
  exact ⟨p,⟨t,⟨i,G.sym r⟩,⟨j,G.sym s⟩⟩,fun _ w =>
    h.only ab (G.sym w.2.1.2) (G.sym w.2.2.2) r s⟩

theorem cell_to_pair (h : Moore G k) (e : y ∈ G.N x) (t : inside G x y p) :
    ∃! s : V × V, cell G x y s.1 s.2 p := by
  obtain ⟨a,i,ai⟩ := coordinate h e t
  obtain ⟨b,j,bj⟩ := coordinate h (G.sym e) t.swap
  exact ⟨(a,b), ⟨t,i,j⟩, fun _ z => Prod.ext (ai _ z.2.1) (bj _ z.2.2)⟩

theorem different_axes (h : Moore G k)
    (u : cell G x y a b p) (v : cell G x y c d q) (s : q ∈ G.N p) :
    a ≠ c ∧ b ≠ d := by
  constructor
  · rintro rfl; exact h.triangle s u.2.1.2 v.2.1.2
  · rintro rfl; exact h.triangle s u.2.2.2 v.2.2.2

/-- A cell has exactly one neighbor in a foreign row. Swap x,y for columns. -/
theorem foreign_row (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (i : c ∈ arm G x y) (n : a ≠ c) :
    ∃! q, q ∈ G.N p ∧ inside G x y q ∧ headAt G x y q c := by
  obtain ⟨cy,cx⟩ := mem_erase.mp i
  have pc : p ≠ c := by rintro rfl; exact u.1.1 cx
  have na : c ∉ G.N p := fun j => n ((coordinate h e u.1).unique u.2.1 ⟨i,j⟩)
  obtain ⟨q,r,s⟩ := h.via pc na
  have tx : q ∉ G.N x := fun v => h.triangle cx v s
  have ty : q ∉ G.N y := by
    intro v
    have m := h.only cy s v (G.sym cx) (G.sym e)
    subst q
    exact u.1.1 (G.sym r)
  exact ⟨q,⟨r,⟨tx,ty⟩,i,G.sym s⟩,fun _ w => h.only pc w.1 (G.sym w.2.2.2) r s⟩

/-- Two ordered rows determine a relation between their column labels. -/
def paired (G : Net V) (x y a c b d : V) : Prop :=
  ∃ p q, cell G x y a b p ∧ cell G x y c d q ∧ q ∈ G.N p

theorem paired.reverse (z : paired G x y a c b d) : paired G x y c a d b := by
  obtain ⟨p,q,u,v,t⟩ := z
  exact ⟨q,p,v,u,G.sym t⟩

theorem row_function (h : Moore G k) (e : y ∈ G.N x)
    (i : a ∈ arm G x y) (j : c ∈ arm G x y) (n : a ≠ c) (l : b ∈ arm G y x) :
    ∃! d, paired G x y a c b d := by
  obtain ⟨p,u,up⟩ := pair_to_cell h e i l
  obtain ⟨q,⟨r,t,o⟩,uq⟩ := foreign_row h e u j n
  obtain ⟨d,v,ud⟩ := coordinate h (G.sym e) t.swap
  refine ⟨d,⟨p,q,u,⟨t,o,v⟩,r⟩,?_⟩
  rintro d' ⟨p',q',u',v',r'⟩
  have pp := up _ u'
  subst p'
  have qq := uq q' ⟨r',v'.1,v'.2.1⟩
  subst q'
  exact ud _ v'.2.2

theorem row_derangement (h : Moore G k) (e : y ∈ G.N x)
    (i : a ∈ arm G x y) (j : c ∈ arm G x y) (n : a ≠ c) :
    (∀ b ∈ arm G y x, ∃! d, paired G x y a c b d) ∧
    (∀ d ∈ arm G y x, ∃! b, paired G x y a c b d) ∧
    (∀ b d, paired G x y a c b d → b ∈ arm G y x ∧ d ∈ arm G y x ∧ b ≠ d) := by
  refine ⟨fun _ l => row_function h e i j n l, ?_, ?_⟩
  · intro d l
    obtain ⟨b,q,u⟩ := row_function h e j i n.symm l
    exact ⟨b,q.reverse,fun _ w => u _ w.reverse⟩
  · rintro b d ⟨p,q,u,v,t⟩
    exact ⟨u.2.2.1,v.2.2.1,(different_axes h u v t).2⟩


variable {w r t : V}

/-- A common neighbor outside the grid would have to be a shared row head. -/
theorem no_exterior (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y c d q) (n : a ≠ c)
    (i : w ∈ G.N p) (j : w ∈ G.N q) : w ∉ G.N x := by
  intro wx
  have wy : w ≠ y := by rintro rfl; exact u.1.2 (G.sym i)
  have l : w ∈ arm G x y := mem_erase.mpr ⟨wy,wx⟩
  have f := (coordinate h e u.1).unique u.2.1 (show headAt G x y p w from ⟨l,i⟩)
  have g := (coordinate h e v.1).unique v.2.1 (show headAt G x y q w from ⟨l,j⟩)
  exact n (f.trans g.symm)

/-- Distinct coordinates in both axes force a one- or two-step grid route. -/
theorem cross_route (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y c d q) (n : a ≠ c) (m : b ≠ d)
    (s : q ∉ G.N p) : ∃! w, inside G x y w ∧ w ∈ G.N p ∧ w ∈ G.N q := by
  have pq : p ≠ q := by
    rintro rfl
    exact n ((coordinate h e u.1).unique u.2.1 v.2.1)
  obtain ⟨w,i,j⟩ := h.via pq s
  have l : inside G x y w :=
    ⟨no_exterior h e u v n i j,no_exterior h (G.sym e) u.swap v.swap m i j⟩
  exact ⟨w,⟨l,i,j⟩,fun _ z => h.only pq z.2.1 z.2.2 i j⟩

/-- A comparison uses only the edges among cells outside the erased row r. -/
def visibleRoute (G : Net V) (x y r p q : V) : Prop :=
  q ∈ G.N p ∨ ∃ w, inside G x y w ∧ r ∉ G.N w ∧ w ∈ G.N p ∧ w ∈ G.N q

/-- Test a candidate column t of the missing neighbor of p in erased row r. -/
def passes (G : Net V) (x y r a b p t : V) : Prop :=
  t ∈ arm G y x ∧ b ≠ t ∧
  ∀ j z, j ≠ a → j ≠ r → cell G x y j t z → visibleRoute G x y r p z

theorem actual_passes (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y r d q) (s : q ∈ G.N p) :
    passes G x y r a b p d := by
  obtain ⟨ar,bd⟩ := different_axes h u v s
  refine ⟨v.2.2.1,bd,?_⟩
  intro j z ja _ f
  by_cases l : z ∈ G.N p
  · exact Or.inl l
  obtain ⟨w,⟨iw,wp,wz⟩,_⟩ := cross_route h e u f ja.symm bd l
  refine Or.inr ⟨w,iw,?_,wp,wz⟩
  intro rw'
  have eq := (foreign_row h e u v.2.1.1 ar).unique
    (show w ∈ G.N p ∧ inside G x y w ∧ headAt G x y w r from
      ⟨wp,iw,v.2.1.1,rw'⟩) ⟨s,v.1,v.2.1⟩
  subst w
  exact h.triangle wz f.2.2.2 v.2.2.2

theorem wrong_witness (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y r d q) (s : q ∈ G.N p)
    (l : t ∈ arm G y x) (bt : b ≠ t) (dt : d ≠ t) :
    ∃ j z, j ≠ a ∧ j ≠ r ∧ cell G x y j t z ∧ ¬visibleRoute G x y r p z := by
  obtain ⟨z,⟨zq,iz,zt⟩,_⟩ := foreign_row h (G.sym e) v.swap l dt
  obtain ⟨j,zj,_⟩ := coordinate h e iz.swap
  have f : cell G x y j t z := ⟨iz.swap,zj,zt⟩
  have pz : p ≠ z := by
    rintro rfl
    exact bt ((coordinate h (G.sym e) u.1.swap).unique u.2.2 zt)
  have ja : j ≠ a := by
    rintro rfl
    exact pz ((foreign_row h e v u.2.1.1 (different_axes h u v s).1.symm).unique
       ⟨G.sym s,u.1,u.2.1⟩ ⟨zq,f.1,f.2.1⟩)
  refine ⟨j,z,ja,(different_axes h v f zq).1.symm,f,?_⟩
  rintro (zp | ⟨w,_,rw',wp,wz⟩)
  · exact h.triangle zp s (G.sym zq)
  · have wq := h.only pz wp wz s (G.sym zq)
    subst w
    exact rw' v.2.1.2

/-- Given the coordinates and surviving grid edges, exactly one label passes
the test. It labels the unique neighbor in the deleted row. -/
theorem recover_row (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (i : r ∈ arm G x y) (n : a ≠ r) :
    (∃! t, passes G x y r a b p t) ∧
    ∀ t, passes G x y r a b p t ↔ ∃ q, cell G x y r t q ∧ q ∈ G.N p := by
  obtain ⟨q,⟨s,iq,qr⟩,_⟩ := foreign_row h e u i n
  obtain ⟨d,qd,_⟩ := coordinate h (G.sym e) iq.swap
  have v : cell G x y r d q := ⟨iq,qr,qd⟩
  have key (t : V) (l : passes G x y r a b p t) : t = d := by
    by_contra td
    obtain ⟨j,z,ja,jr,f,bad⟩ := wrong_witness h e u v s l.1 l.2.1 (Ne.symm td)
    exact bad (l.2.2 j z ja jr f)
  refine ⟨⟨d,actual_passes h e u v s,key⟩,?_⟩
  intro t
  constructor
  · intro l
    rw [key t l]
    exact ⟨q,v,s⟩
  · rintro ⟨z,f,w⟩
    exact actual_passes h e u f w

/-- A missed cell across both coordinates must use the missing neighbor as
its unique intermediate vertex in the full grid. -/
theorem forced_intermediate (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y r d q) (s : q ∈ G.N p)
    (f : cell G x y c t w) (ca : c ≠ a) (bt : b ≠ t)
    (bad : ¬visibleRoute G x y r p w) : w ∈ G.N q := by
  obtain ⟨z,⟨iz,zp,zw⟩,_⟩ := cross_route h e u f ca.symm bt (fun m => bad (.inl m))
  have rz : r ∈ G.N z := by
    by_contra nr
    exact bad (.inr ⟨z,iz,nr,zp,zw⟩)
  have eq := (foreign_row h e u v.2.1.1 (different_axes h u v s).1).unique
    (show z ∈ G.N p ∧ inside G x y z ∧ headAt G x y z r from
      ⟨zp,iz,v.2.1.1,rz⟩) ⟨s,v.1,v.2.1⟩
  subst z
  exact G.sym zw

/-- Every incorrect candidate (apart from the source column) misses
exactly one eligible cell within two visible steps. -/
theorem one_miss (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y r d q) (s : q ∈ G.N p)
    (l : t ∈ arm G y x) (bt : b ≠ t) (dt : d ≠ t) :
    ∃! z, ∃ j, j ≠ a ∧ j ≠ r ∧ cell G x y j t z ∧ ¬visibleRoute G x y r p z := by
  obtain ⟨j,z,ja,jr,f,bad⟩ := wrong_witness h e u v s l bt dt
  refine ⟨z,⟨j,ja,jr,f,bad⟩,?_⟩
  rintro w ⟨i,ia,_,g,miss⟩
  have qt : q ≠ t := by rintro rfl; exact v.1.2 (mem_erase.mp l).2
  exact h.only qt (forced_intermediate h e u v s g ia bt miss) (G.sym g.2.2.2)
    (forced_intermediate h e u v s f ja bt bad) (G.sym f.2.2.2)

/-- Among columns other than the source column, exactly the column of the
hidden neighbor is absent from the visible neighbor list. -/
theorem column_gap (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y r d q) (s : q ∈ G.N p)
    (l : t ∈ arm G y x) (bt : b ≠ t) :
    t = d ↔ ¬ ∃ w, w ∈ G.N p ∧ inside G x y w ∧ r ∉ G.N w ∧ t ∈ G.N w := by
  constructor
  · rintro rfl ⟨w,wp,iw,nr,tw⟩
    have eq := (foreign_row h (G.sym e) u.swap l bt).unique
      (show w ∈ G.N p ∧ inside G y x w ∧ headAt G y x w t from
        ⟨wp,iw.swap,l,tw⟩) ⟨s,v.1.swap,v.2.2⟩
    subst w
    exact nr v.2.1.2
  · intro gap
    obtain ⟨w,⟨wp,iw,wt⟩,_⟩ := foreign_row h (G.sym e) u.swap l bt
    have rw' : r ∈ G.N w := by
      by_contra nr
      exact gap ⟨w,wp,iw.swap,nr,wt.2⟩
    have eq := (foreign_row h e u v.2.1.1 (different_axes h u v s).1).unique
      (show w ∈ G.N p ∧ inside G x y w ∧ headAt G x y w r from
        ⟨wp,iw.swap,v.2.1.1,rw'⟩) ⟨s,v.1,v.2.1⟩
    subst w
    exact (coordinate h (G.sym e) v.1.swap).unique wt v.2.2

/-- A single visible source reveals all other grid neighbors of its
missing neighbor by the complementary two-step test. -/
theorem hidden_star (h : Moore G k) (e : y ∈ G.N x)
    (u : cell G x y a b p) (v : cell G x y r d q) (s : q ∈ G.N p)
    (f : cell G x y c t w) (n : p ≠ w) :
    w ∈ G.N q ↔ c ≠ a ∧ t ≠ b ∧ ¬visibleRoute G x y r p w := by
  constructor
  · intro wq
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      have eq := h.only n s (G.sym wq) u.2.1.2 f.2.1.2
      exact v.1.1 (eq.symm ▸ (mem_erase.mp u.2.1.1).2)
    · rintro rfl
      have eq := h.only n s (G.sym wq) u.2.2.2 f.2.2.2
      exact v.1.2 (eq.symm ▸ (mem_erase.mp u.2.2.1).2)
    · rintro (wp | ⟨z,_,nr,zp,zw⟩)
      · exact h.triangle wp s (G.sym wq)
      · have eq := h.only n zp zw s (G.sym wq)
        subst z
        exact nr v.2.1.2
  · rintro ⟨ca,tb,bad⟩
    exact forced_intermediate h e u v s f ca tb.symm bad

#print axioms column_gap
#print axioms hidden_star
#print axioms arm_size
#print axioms coordinate
#print axioms pair_to_cell
#print axioms cell_to_pair
#print axioms different_axes
#print axioms foreign_row
#print axioms row_derangement
#print axioms cross_route
#print axioms actual_passes
#print axioms wrong_witness
#print axioms one_miss
#print axioms recover_row

end Shortcuts.Horizon.EdgeGrid
