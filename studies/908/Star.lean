import Model
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
namespace Star908
open T907

variable {α β : Type}
def total (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem sumPerm {l r : List α} (p : List.Perm l r) (f : α → Nat) :
    total l f = total r f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ ih iz => exact ih.trans iz

theorem exhaust [DecidableEq α] (xs ys : List α) (q : xs.Nodup)
    (h : xs.length=ys.length) (all : ∀ i ∈ xs, i ∈ ys) : List.Perm xs ys := by
  induction xs generalizing ys with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero h.symm]
  | cons j l ih =>
    have b := all j (List.mem_cons_self ..)
    obtain ⟨u,w⟩ := List.nodup_cons.mp q
    have z : l.Perm (ys.erase j) := by
      apply ih _ w
      · rw [List.length_erase_of_mem b,←h,List.length_cons]; omega
      · intro i v
        have : i≠j := by intro a; exact u (a ▸ v)
        exact (List.mem_erase_of_ne this).mpr (all i (List.mem_cons_of_mem _ v))
    exact (List.Perm.cons _ z).trans (List.perm_cons_erase b).symm

-- The two anchors have children A(i), B(i) with a direct matching.
inductive Site
  | branch (c : Pt)
  | A (i : Pt)
  | B (i : Pt)
  | cell (c x y : Pt)
  deriving DecidableEq
open Site

structure Graph where
  adj : Site → Site → Prop
  rev : ∀ {a b}, adj a b → adj b a
  triangle : ∀ {a b d}, adj a b → adj b d → adj a d → False
  square : ∀ {a b u v}, a≠b → adj a u → adj b u → adj a v → adj b v → u=v
  spine : ∀ i, adj (A i) (B i)

structure Arc where
  c : Pt
  x : Pt
  y : Pt
  nonzero : c≠zero
  openArc : x≠y

def Arc.site (u : Arc) := cell u.c u.x u.y
def Corner (G : Graph) (u : Arc) :=
  G.adj u.site (A u.x) ∧ G.adj u.site (B u.y)

variable {G : Graph} {z u v : Arc}

theorem avoid (a : Corner G z) (b : Corner G u) (e : G.adj z.site u.site) :
    z.x≠u.x ∧ z.y≠u.y ∧ z.y≠u.x ∧ z.x≠u.y := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h; exact G.triangle e b.1 (h ▸ a.1)
  · intro h; exact G.triangle e b.2 (h ▸ a.2)
  · intro h
    have r : z.site≠A u.x := by simp [Arc.site]
    have s := G.square r e (G.rev b.1) a.2 (h ▸ G.spine z.y)
    simp [Arc.site] at s
  · intro h
    have r : u.site≠A z.x := by simp [Arc.site]
    have s := G.square r (G.rev e) (G.rev a.1) b.2 (h ▸ G.spine z.x)
    simp [Arc.site] at s

theorem separate (b : Corner G u) (c : Corner G v)
    (e : G.adj z.site u.site) (f : G.adj z.site v.site) (ne : u.c≠v.c) :
    u.x≠v.x ∧ u.y≠v.y := by
  have d : u.site≠v.site := by simp [Arc.site,ne]
  constructor
  · intro h
    have w := G.square d (G.rev e) (G.rev f) b.1 (h.symm ▸ c.1)
    simp [Arc.site] at w
  · intro h
    have w := G.square d (G.rev e) (G.rev f) b.2 (h.symm ▸ c.2)
    simp [Arc.site] at w

def points := (List.finRange 8).flatMap fun i => (List.finRange 7).map fun j => (i,j)
theorem present : ∀ i : Fin 8, ∀ j : Fin 7, (i,j)∈points := by decide +kernel

structure Full (G : Graph) (z : Arc) where
  ns : List Arc
  len : ns.length=54
  one : (z.c :: ns.map Arc.c).Nodup
  home : Corner G z
  ok : ∀ u ∈ ns, Corner G u ∧ G.adj z.site u.site

theorem lists (s : Full G z) :
    (z.x :: z.y :: s.ns.map Arc.x).Perm points ∧
    (z.x :: z.y :: s.ns.map Arc.y).Perm points ∧
    (zero :: z.c :: s.ns.map Arc.c).Perm points := by
  have a : ∀ u ∈ s.ns, z.x≠u.x ∧ z.y≠u.y ∧ z.y≠u.x ∧ z.x≠u.y := by
    intro u h
    exact avoid s.home (s.ok u h).1 (s.ok u h).2
  have w : List.Pairwise (fun u v => u.c≠v.c) s.ns :=
    List.pairwise_map.mp (List.nodup_cons.mp s.one).2
  have t : List.Pairwise (fun u v => u.x≠v.x ∧ u.y≠v.y) s.ns := by
    apply List.Pairwise.imp_of_mem _ w
    intro i j hi hj ne
    exact separate (s.ok i hi).1 (s.ok j hj).1 (s.ok i hi).2 (s.ok j hj).2 ne
  have x : (s.ns.map Arc.x).Nodup := List.pairwise_map.mpr (t.imp (fun h => h.1))
  have y : (s.ns.map Arc.y).Nodup := List.pairwise_map.mpr (t.imp (fun h => h.2))
  have h : points.length=56 := by decide +kernel
  have m : ∀ p : Pt, p∈points := fun p => present p.1 p.2
  refine ⟨exhaust _ _ ?_ (by simp [s.len,h]) (fun p _ => m p),
    exhaust _ _ ?_ (by simp [s.len,h]) (fun p _ => m p),
    exhaust _ _ ?_ (by simp [s.len,h]) (fun p _ => m p)⟩
  · simp only [List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and]
    exact ⟨⟨z.openArc,fun u h => (a u h).1.symm⟩,fun u h => (a u h).2.2.1.symm,x⟩
  · simp only [List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and]
    exact ⟨⟨z.openArc,fun u h => (a u h).2.2.2.symm⟩,fun u h => (a u h).2.1.symm,y⟩
  · refine List.nodup_cons.mpr ⟨?_, s.one⟩
    simp only [List.mem_cons,List.mem_map,not_or,not_exists,not_and]
    exact ⟨z.nonzero.symm,fun u _ => u.nonzero⟩


def crossing (f : Pt → Nat) (u : Arc) := (f u.x+f u.y)%2

theorem splitSum (ns : List Arc) (f : Pt → Nat) :
    total ns (crossing f)%2 =
    (total (ns.map Arc.x) f + total (ns.map Arc.y) f)%2 := by
  induction ns with
  | nil => rfl
  | cons u ns ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    unfold crossing at *
    omega

theorem evenAt (s : Full G z) (f : Pt → Nat) :
    total s.ns (crossing f)%2=0 := by
  obtain ⟨a,b,_⟩ := lists s
  have m := (sumPerm a f).trans (sumPerm b f).symm
  rw [splitSum]
  simp only [total,List.map_cons,List.sum_cons] at *
  omega

theorem projected (s : Full G z) (f g : Pt → Nat)
    (matchAll : ∀ u ∈ s.ns, crossing f u=g u.c) :
    (g zero+g z.c)%2=total points g%2 := by
  have eq : total s.ns (crossing f)=total (s.ns.map Arc.c) g := by
    unfold total
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left matchAll)
  have p := sumPerm (lists s).2.2 g
  have a := evenAt s f
  rw [eq] at a
  simp only [total,List.map_cons,List.sum_cons] at *
  omega

def bit (d i : Fin 8) := (i.val >>> d.val)%2
def colour (d : Fin 8) (a : Pt) := bit d a.1

theorem bitXor : ∀ d i j : Fin 8,
    (bit d i+bit d j)%2=bit d (flip i j) := by decide +kernel

theorem countBits : ∀ d : Fin 8, colour d zero=0 ∧ total points (colour d)%2=0 :=
  by decide +kernel

theorem block (s : Full G z)
    (fixed : ∀ u ∈ s.ns, u.y=move u.c u.x) : z.c.1=0 := by
  have w : ∀ d : Fin 8, bit d z.c.1=0 := by
    intro d
    have a := projected s (colour d) (colour d) (by
      intro u hu
      have c : owner u.x u.y=u.c := by rw [fixed u hu]; exact recover _ _ _ _
      have m := bitXor d u.x.1 u.y.1
      have n : flip u.x.1 u.y.1=u.c.1 := congrArg Prod.fst c
      rw [n] at m
      exact m)
    rw [(countBits d).1,(countBits d).2,Nat.zero_add] at a
    unfold colour bit at *
    omega
  have small : ∀ i : Fin 8, bit 0 i=0 → bit 1 i=0 → bit 2 i=0 → i=0 :=
    by decide +kernel
  exact small _ (w 0) (w 1) (w 2)

theorem localGap (a : Fin 8) (ha : a≠0) (t : Fin 7) 
    (hz : z.c=(a,t)) (s : Full G z)
    (fixed : ∀ u ∈ s.ns, u.y=move u.c u.x) : False := by
  have h := block s fixed
  rw [hz] at h
  exact ha h

theorem budget (filled missing : Nat)
    (inc : 2*filled+missing=55*56*54)
    (loss : 49*56≤missing) : filled≤81788 := by omega

theorem whole (m : Nat) (h : 56*m≤81788) : m≤1460 := by omega

end Star908

#print axioms Star908.sumPerm
#print axioms Star908.exhaust
#print axioms Star908.avoid
#print axioms Star908.separate
#print axioms Star908.present
#print axioms Star908.lists
#print axioms Star908.splitSum
#print axioms Star908.evenAt
#print axioms Star908.projected
#print axioms Star908.bitXor
#print axioms Star908.countBits
#print axioms Star908.block
#print axioms Star908.localGap
#print axioms Star908.budget
#print axioms Star908.whole
