import Star
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
namespace Repair908
open T907 Star908
variable {G : Graph} {z : Arc}

-- A row selected by mark has every arc crossing. A full vertex in
-- an unselected row must see one more crossing when the sum is odd.
theorem needs (s : Full G z) (f mark : Pt → Nat)
    (bit : ∀ c, mark c≤1)
    (root : mark zero=0) (skip : mark z.c=0)
    (forced : ∀ u ∈ s.ns, mark u.c=1 → crossing f u=1)
    (count : total points mark%2=1) :
    ∃ u ∈ s.ns, mark u.c=0 ∧ crossing f u=1 := by
  apply Classical.byContradiction
  intro none
  have bad := projected s f mark (by
    intro u h
    have := bit u.c
    by_cases a : mark u.c=1
    · exact (forced u h a).trans a.symm
    · have b : crossing f u≠1 := fun k => none ⟨u,h,by omega,k⟩
      unfold crossing at *
      omega)
  omega

-- A donor can serve at most one vertex of a given branch.
theorem oneClient (zs : List Arc) (pick : Arc → Arc)
    (nd : (zs.map Arc.site).Nodup)
    (unique : ∀ i∈zs, ∀ j∈zs, (pick i).site=(pick j).site → i.site=j.site) :
    (zs.map (fun i => (pick i).site)).Nodup := by
  have a : List.Pairwise (fun u v => u.site≠v.site) zs := List.pairwise_map.mp nd
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ a
  intro i j hi hj h e
  exact h (unique i hi j hj e)

theorem demand (p loss served : Nat) (f : served+loss=56)
    (capacity : served+p≤56) : p≤loss := by omega

theorem fourRows (p q r s : Nat) (whole : p+q+r+s=56) :
    14≤p ∨ 14≤q ∨ 14≤r ∨ 14≤s := by omega

-- For any balanced bit, a score of zero, one or all shifts on
-- the selected rows obstructs completion.
def scalar (a b : Nat) :=
  (((a%2)*(b%2)+(a/2%2)*(b/2%2)+(a/4%2)*(b/4%2))%2)
def sum4 (a b c d i : Nat) :=
  scalar i a + scalar i b + scalar i c + scalar i d
def bad4 (a b c d : Nat) :=
  (List.range 7).any fun j =>
    let p := sum4 a b c d (j+1)
    decide (p≤1 ∨ p=4)

theorem classify : ∀ a b c d : Fin 8, bad4 a.val b.val c.val d.val=true :=
  by decide +kernel

theorem cut (a b c d : Fin 8) :
    ∃ i, 1≤i ∧ i≤7 ∧ (sum4 a.val b.val c.val d.val i≤1 ∨
       sum4 a.val b.val c.val d.val i=4) := by
  have h := classify a b c d
  unfold bad4 at h
  obtain ⟨j,m,t⟩ := List.any_eq_true.mp h
  have := List.mem_range.mp m
  exact ⟨j+1,by omega,by omega,of_decide_eq_true t⟩

-- Endpoint deficits at the chosen cut. A row with p of the
-- exceptional 56 arcs is short by at least p when the minority is 1.
structure Test (w r : Nat) where
  fees : List Nat
  n : fees.length=r
  gap : Nat
  none : w=0 ∨ w=r → 28*56≤gap
  one : w=1 → fees.sum=56 ∧ fees.sum≤gap

theorem holes {a b c d : Fin 8} (loss : Nat)
    (tr : ∀ i, 1≤i → i≤7 → ∃ t : Test (sum4 a.val b.val c.val d.val i) 4,
      t.gap≤loss) : 56≤loss := by
  obtain ⟨i,h,g,v⟩ := cut a b c d
  obtain ⟨t,u⟩ := tr i h g
  have := t.none
  have := t.one
  omega

-- The four new rows use shifts 0,1,2,4. Counts for each of
-- the three singleton cuts charge the same four loss variables.
theorem stronger (a b c d : Nat)
    (i : 10≤a ∧ 26≤b ∧ 10≤c ∧ 10≤d)
    (j : 12≤a ∧ 10≤b ∧ 10≤c ∧ 24≤d)
    (k : 20≤a ∧ 6≤b ∧ 22≤c ∧ 8≤d) :
    92≤a+b+c+d ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d := by omega

theorem partialFloor (m missing : Nat)
    (all : m+missing=1485) (ends : 4≤2*missing) : m≤1483 := by omega


theorem shorter {α : Type} [DecidableEq α] (xs ys : List α) (nd : xs.Nodup)
    (h : ∀ x ∈ xs, x ∈ ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih =>
    have b := h a (List.mem_cons_self ..)
    obtain ⟨u,w⟩ := List.nodup_cons.mp nd
    have p : l.length≤(ys.erase a).length := by
      apply ih _ w
      intro i hi
      have ne : i≠a := by intro e; exact u (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (h i (List.mem_cons_of_mem _ hi))
    rw [List.length_erase_of_mem b] at p
    have z : 0<ys.length := List.length_pos_of_mem b
    rw [List.length_cons]; omega

-- All complete clients of one branch, for one cut. The stock is a
-- list containing every possible remaining crossing donor site.
structure Supply (G : Graph) where
  row : Pt
  clients : List Arc
  stock : List Site
  separateSites : (clients.map Arc.site).Nodup
  hub : ∀ z ∈ clients, G.adj z.site (Site.branch row)

def Ready (d : Supply G) (z : Arc) :=
  ∃ u : Arc, u.site ∈ d.stock ∧ G.adj z.site u.site

theorem readyAt (d : Supply G) (s : Full G z) (f mark : Pt → Nat)
    (bit : ∀ c, mark c≤1) (root : mark zero=0) (skip : mark z.c=0)
    (forced : ∀ u ∈ s.ns, mark u.c=1 → crossing f u=1)
    (count : total points mark%2=1)
    (holds : ∀ u ∈ s.ns, mark u.c=0 → crossing f u=1 → u.site ∈ d.stock) :
    Ready d z := by
  obtain ⟨u,m,b,c⟩ := needs s f mark bit root skip forced count
  exact ⟨u,holds u m b c,(s.ok u m).2⟩

theorem serve (d : Supply G) (a : ∀ z ∈ d.clients, Ready d z) :
    d.clients.length≤d.stock.length := by
  classical
  unfold Ready at a
  let pick (z : Arc) := if h : z ∈ d.clients then Classical.choose (a z h) else z
  have b : ∀ z ∈ d.clients, (pick z).site ∈ d.stock ∧ G.adj z.site (pick z).site := by
    intro z h
    simp only [pick,dif_pos h]
    exact Classical.choose_spec (a z h)
  have j : (d.clients.map (fun z => (pick z).site)).Nodup := by
    apply oneClient d.clients pick d.separateSites
    intro i hi k hk eq
    by_cases ne : i.site=k.site
    · exact ne
    · have s := G.square ne (d.hub i hi) (d.hub k hk) ((b i hi).2) (eq.symm ▸ (b k hk).2)
      simp [Arc.site] at s
  have v := shorter _ d.stock j (by
    intro x hx
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp hx
    exact (b z h).1)
  simpa only [List.length_map] using v

theorem siteLoss (d : Supply G) (a : ∀ z ∈ d.clients, Ready d z) (p loss : Nat)
    (count : d.clients.length+loss=56)
    (outside : d.stock.length+p≤56) : p≤loss := by
  have := serve d a
  omega

end Repair908

#print axioms Repair908.needs
#print axioms Repair908.oneClient
#print axioms Repair908.demand
#print axioms Repair908.fourRows
#print axioms Repair908.classify
#print axioms Repair908.cut
#print axioms Repair908.holes
#print axioms Repair908.stronger
#print axioms Repair908.partialFloor
#print axioms Repair908.shorter
#print axioms Repair908.readyAt
#print axioms Repair908.serve
#print axioms Repair908.siteLoss
