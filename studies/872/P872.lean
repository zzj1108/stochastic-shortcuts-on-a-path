import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace S872

variable {V : Type}
-- Number the hexagon 0,...,5. Its three opposite-pair centres are 6,7,8.
abbrev Slot := Fin 9
def row : Slot → List Slot
  | 0 => [1,5,6]
  | 1 => [0,2,7]
  | 2 => [1,3,8]
  | 3 => [2,4,6]
  | 4 => [3,5,7]
  | 5 => [4,0,8]
  | 6 => [0,3]
  | 7 => [1,4]
  | 8 => [2,5]
def E (i j : Slot) := j ∈ row i
instance (i j : Slot) : Decidable (E i j) := inferInstanceAs (Decidable (j ∈ row i))

structure Geometry (V : Type) where
  A : V → V → Prop
  sym : ∀ {x y}, A x y → A y x
  loop : ∀ {x}, ¬A x x
  tri : ∀ {x y z}, A x y → A x z → ¬A y z
  unique : ∀ {x y a b}, x≠y → A x a → A y a → A x b → A y b → a=b
  meet : ∀ {x y}, x≠y → ¬A x y → ∃ z, A x z ∧ A y z

namespace Geometry
variable {G : Geometry V}
theorem ne (G : Geometry V) {x y : V} (a : G.A x y) : x≠y := fun h => G.loop (h ▸ a)

structure Tile (G : Geometry V) (p : Slot → V) : Prop where
  inj : ∀ {i j}, p i=p j → i=j
  edge : ∀ i j, G.A (p i) (p j) ↔ E i j

-- The Petersen model is the induced nine-point tile plus the tenth point
-- adjacent precisely to the three tips.
def Petersen (G : Geometry V) :=
  ∃ (p : Slot → V) (z : V), G.Tile p ∧ (∀ i, z≠p i) ∧
    ∀ i, G.A z (p i) ↔ i=6 ∨ i=7 ∨ i=8

def FlipAt (G : Geometry V) (p : Slot → V) (z : V) :=
  G.A z (p 7) ∧ G.A z (p 8)

def old : Slot → Slot
  | 0 => 1
  | 1 => 2
  | 2 => 8
  | 3 => 5
  | 4 => 4
  | 5 => 7
  | 6 => 0
  | 7 => 3
  | 8 => 6
def turn (p : Slot → V) (z : V) (i : Slot) := if i=8 then z else p (old i)

theorem slotFacts :
    (∀ i : Slot, E 6 i ↔ i=0 ∨ i=3) ∧
    (∀ i : Slot, ¬(E i 7 ∧ E i 8)) ∧
    (∀ i : Slot, ¬(E 6 i ∧ E 7 i)) ∧
    (∀ i : Slot, i≠6 → i≠7 → i≠8 → E 7 i ∨ E 8 i ∨ (E 7 (if i=0 then 1 else 4) ∧ E i (if i=0 then 1 else 4))) ∧
    (∀ i : Slot, i≠8 → old i ≠ 6) ∧
    (∀ i j : Slot, old i=old j → i=j) ∧
    (∀ i j : Slot, i≠8 → j≠8 → (E (old i) (old j) ↔ E i j)) ∧
    (∀ i : Slot, i≠8 → (old i=7 ∨ old i=8 ↔ E 8 i)) ∧
    (∀ i j : Slot, E i j ↔ E j i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

variable {p : Slot → V} {z : V}
theorem getFlip (a : G.Tile p) : ∃ z, G.FlipAt p z := by
  obtain ⟨t,h,k⟩ := G.meet (x:=p 7) (y:=p 8) (fun e => (by decide : (7:Slot)≠8) (a.inj e))
    (fun e => (by decide : ¬E 7 8) ((a.edge _ _).mp e))
  exact ⟨t,G.sym h,G.sym k⟩
theorem uniqueFlip (a : G.Tile p) {u : V} (f : G.FlipAt p z) (g : G.FlipAt p u) : z=u :=
  G.unique (x:=p 7) (y:=p 8) (fun e => (by decide : (7:Slot)≠8) (a.inj e))
    (G.sym f.1) (G.sym f.2) (G.sym g.1) (G.sym g.2)

theorem fresh (a : G.Tile p) (f : G.FlipAt p z) (i : Slot) : z≠p i := by
  intro h
  subst z
  exact slotFacts.2.1 i ⟨(a.edge _ _).mp f.1,(a.edge _ _).mp f.2⟩

theorem onlyTips (a : G.Tile p) (f : G.FlipAt p z) (i : Slot) (h : i≠6) :
    G.A z (p i) ↔ i=7 ∨ i=8 := by
  constructor
  · intro e
    by_cases g : i=7
    · exact Or.inl g
    by_cases d : i=8
    · exact Or.inr d
    rcases slotFacts.2.2.2.1 i h g d with u|u|⟨k,l⟩
    · exact False.elim (G.tri f.1 e ((a.edge _ _).mpr u))
    · exact False.elim (G.tri f.2 e ((a.edge _ _).mpr u))
    · let j : Slot := if i=0 then 1 else 4
      have n : p 7≠p i := fun eq => g (a.inj eq.symm)
      exact False.elim (fresh a f j (G.unique n (G.sym f.1) (G.sym e) ((a.edge _ _).mpr k) ((a.edge _ _).mpr l)))
  · rintro (rfl|rfl)
    · exact f.1
    · exact f.2

theorem close (a : G.Tile p) (f : G.FlipAt p z) (e : G.A (p 6) z) : G.Petersen := by
  refine ⟨p,z,a,fresh a f,?_⟩
  intro i
  by_cases h : i=6
  · subst i;exact ⟨fun _ => Or.inl rfl,fun _ => G.sym e⟩
  rw [onlyTips a f i h,or_iff_right h]

theorem turnTile (a : G.Tile p) (f : G.FlipAt p z) : G.Tile (turn p z) := by
  obtain ⟨_,_,_,_,d,inj,edge,link,sym⟩ := slotFacts
  have tip : ∀ i, i≠8 → (G.A z (p (old i)) ↔ E 8 i) :=
    fun i h => (onlyTips a f _ (d i h)).trans (link i h)
  constructor
  · intro i j h
    unfold turn at h
    split at h <;> split at h
    · exact ‹i=8›.trans ‹j=8›.symm
    · exact False.elim (fresh a f _ h)
    · exact False.elim (fresh a f _ h.symm)
    · exact inj _ _ (a.inj h)
  · intro i j
    by_cases g : i=8
    · subst i
      by_cases h : j=8
      · subst j;exact iff_of_false G.loop (by decide)
      simpa only [turn,if_pos rfl,if_neg h] using tip j h
    by_cases h : j=8
    · subst j
      simp only [turn,if_pos rfl,if_neg g]
      exact (show G.A (p (old i)) z ↔ G.A z (p (old i)) from ⟨G.sym,G.sym⟩).trans
        ((tip i g).trans (sym 8 i))
    simp only [turn,if_neg g,if_neg h]
    exact (a.edge _ _).trans (edge i j g h)


-- After the tip at 6 is removed the old positions 0,3 and the point z
-- are tips. At the old vertex 0 a second flip (removing 3) creates a
-- genuinely fourth branch. Its two endpoints in the old tile are 7,8.
theorem fourthBranch (a : G.Tile p) (f : G.FlipAt p z) (o : ¬G.A (p 6) z) :
    ∃ d, G.A (p 0) d ∧ G.A z d ∧ (∀ j, d≠p j) ∧ d≠z := by
  have t := turnTile a f
  have n : ¬G.A (p 0) z := fun e =>
    (by decide : ¬E 6 8) ((t.edge 6 8).mp e)
  obtain ⟨d,k,m⟩ := G.meet (Ne.symm (fresh a f 0)) n
  refine ⟨d,k,m,?_,Ne.symm (G.ne m)⟩
  intro j e
  subst d
  by_cases u : j=6
  · subst j;exact o (G.sym m)
  rcases (onlyTips a f j u).mp m with rfl|rfl
  · exact (by decide : ¬E 0 7) ((a.edge _ _).mp k)
  · exact (by decide : ¬E 0 8) ((a.edge _ _).mp k)

def In (p : Slot → V) (x : V) := ∃ i, p i=x

-- An oriented chart of a nonbacktracking walk. Position 6 leaves,
-- position 0 leaves next, and the old positions 7,8 specify the new point.
structure Walk (G : Geometry V) where
  q : Nat → Slot → V
  t : Nat → V
  tile : ∀ i, G.Tile (q i)
  flip : ∀ i, G.FlipAt (q i) (t i)
  advance : ∀ i x, In (q (i+1)) x ↔ (In (q i) x ∧ x ≠ q i 6) ∨ x=t i
  next : ∀ i, q (i+1) 6=q i 0
  enter : ∀ i, q (i+1) 7=t i
  third : ∀ i, q (i+1) 8=q i 3

namespace Walk
variable (W : Walk G)
def r (i : Nat) := W.q i 6
def s (i : Nat) := W.q i 3
def live (i : Nat) (x : V) := In (W.q i) x
def Period (n : Nat) := ∀ i, W.q (i+n)=W.q i ∧ W.t (i+n)=W.t i
theorem perR {n : Nat} (h : W.Period n) (i : Nat) : W.r (i+n)=W.r i := by
  unfold r;rw [(h i).1]
theorem perS {n : Nat} (h : W.Period n) (i : Nat) : W.s (i+n)=W.s i := by
  unfold s;rw [(h i).1]
theorem step (i : Nat) (x : V) :
    W.live (i+1) x ↔ (W.live i x ∧ x≠W.r i) ∨ x=W.t i := W.advance _ _
theorem out (i : Nat) : ¬W.live i (W.t i) := by
  rintro ⟨j,h⟩; exact fresh (W.tile i) (W.flip i) j h.symm
theorem gone (i : Nat) : ¬W.live (i+1) (W.r i) := by
  intro h
  rcases (W.step _ _).mp h with b|b
  · exact b.2 rfl
  · exact fresh (W.tile i) (W.flip i) 6 b.symm
theorem lr (i : Nat) : W.live i (W.r i) := ⟨6,rfl⟩
theorem ls (i : Nat) : W.live i (W.s i) := ⟨3,rfl⟩
theorem rn (i : Nat) : W.r (i+1)=W.q i 0 := W.next i
theorem look (i : Nat) : W.live i (W.r (i+1)) := ⟨0,(W.rn i).symm⟩
theorem ahead (i : Nat) : W.live (i+1) (W.s i) := ⟨8,W.third i⟩
theorem arrive (i : Nat) : W.live (i+1) (W.t i) := ⟨7,W.enter i⟩
theorem walkR (i : Nat) : G.A (W.r i) (W.r (i+1)) := by
  rw [W.rn i];exact ((W.tile i).edge 6 0).mpr (by decide)
theorem walkS (i : Nat) : G.A (W.r i) (W.s i) :=
  ((W.tile i).edge 6 3).mpr (by decide)
theorem walkT (i : Nat) : G.A (W.t i) (W.t (i+1)) := by
  rw [←W.enter i];exact G.sym (W.flip (i+1)).1
theorem cross (i : Nat) : G.A (W.s i) (W.t (i+1)) := by
  unfold s;rw [←W.third i];exact G.sym (W.flip (i+1)).2
theorem only (i : Nat) {x : V} (h : W.live i x) (e : G.A (W.r i) x) :
    x=W.r (i+1) ∨ x=W.s i := by
  obtain ⟨j,rfl⟩ := h
  rw [W.rn i]
  rcases (slotFacts.1 j).mp (((W.tile i).edge 6 j).mp e) with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
theorem sep (i : Nat) : W.s i ≠ W.r (i+1) := by
  rw [W.rn i];exact fun h => (by decide : (3:Slot)≠0) ((W.tile i).inj h)
theorem noCommon (i : Nat) {x : V} (h : W.live (i+1) x) (a : G.A (W.r (i+1)) x)
    (b : G.A (W.t i) x) : False := by
  obtain ⟨j,rfl⟩ := h
  rw [←W.enter i] at b
  exact slotFacts.2.2.1 j ⟨((W.tile _).edge 6 j).mp a,((W.tile _).edge 7 j).mp b⟩
theorem noEdge (i : Nat) : ¬G.A (W.r (i+1)) (W.t i) := by
  rw [←W.enter i]
  exact fun h => (by decide : ¬E 6 7) (((W.tile _).edge 6 7).mp h)
theorem backR (i : Nat) : W.r i≠W.r (i+2) :=
  fun h => W.gone i (h.symm ▸ W.look (i+1))
theorem backT (i : Nat) : W.t i≠W.t (i+2) := by
  have v : W.live (i+2) (W.t i) := (W.step _ _).mpr (.inl ⟨W.arrive i,
    fun e => (by decide : (7:Slot)≠6) ((W.tile (i+1)).inj ((W.enter i).trans e))⟩)
  exact fun e => W.out (i+2) (e ▸ v)


def OpenPath := ∀ i, ¬G.A (W.r i) (W.t i)
theorem absentImpliesOpen (n : ¬G.Petersen) : W.OpenPath :=
  fun i e => n (close (W.tile i) (W.flip i) e)

-- No removal is reversed in the next three moves of an open path.
theorem away (u : W.OpenPath) (i j : Nat) (h : j≤3) : W.r i ≠ W.t (i+j) := by
  intro e
  have a := W.walkR i
  have b := W.walkS i
  have c := W.cross i
  have f := W.walkR (i+1)
  have d := W.walkS (i+1)
  have l := W.cross (i+1)
  match j with
  | 0 => exact W.out i (e ▸ W.lr i)
  | 1 => exact u (i+1) (e ▸ G.sym a)
  | 2 => exact G.tri (G.sym a) d (e.symm ▸ G.sym l)
  | 3 =>
    have k : G.A (W.r i) (W.s (i+2)) := e.symm ▸ G.sym (W.cross (i+2))
    have t := G.unique (W.backR i) a (G.sym f) k (W.walkS (i+2))
    exact W.gone (i+1) (t.symm ▸ W.ls (i+2))
  | _+4 => omega

-- The entering point cannot leave in fewer than four steps.
theorem inside (i j : Nat) (h : j≤3) : W.t i ≠ W.r (i+j) := by
  intro e
  match j with
  | 0 => exact W.out i (e.symm ▸ W.lr i)
  | 1 => exact (by decide : (7:Slot)≠6) ((W.tile (i+1)).inj ((W.enter i).trans e))
  | 2 => exact W.noEdge i (e.symm ▸ W.walkR (i+1))
  | 3 => exact W.noCommon i (W.look (i+1)) (W.walkR (i+1)) (e.symm ▸ G.sym (W.walkR (i+2)))
  | _+4 => omega

theorem removal (i n : Nat) (a : 0<n) (h : W.Period n) :
    ∃ j, 1≤j ∧ j<n ∧ W.t i=W.r (i+j) := by
  apply Classical.byContradiction
  intro bad
  have liveAll : ∀ k : Nat, k+1≤n → W.live (i+(k+1)) (W.t i) := by
    intro k
    induction k with
    | zero => exact fun _ => W.arrive i
    | succ k ih =>
      intro b
      exact (W.step _ _).mpr (.inl ⟨ih (by omega),fun e => bad ⟨k+1,by omega,by omega,e⟩⟩)
  have t := liveAll (n-1) (by omega)
  rw [Nat.sub_add_cancel a] at t
  unfold live at t
  rw [(h i).1] at t
  exact W.out i t

theorem lag (u : W.OpenPath) {n : Nat} (a : 0<n) (h : W.Period n) (i : Nat) :
    ∃ j, 4≤j ∧ j+4≤n ∧ W.t i=W.r (i+j) := by
  obtain ⟨j,_,b,e⟩ := W.removal i n a h
  refine ⟨j,?_,?_,e⟩
  · exact Nat.le_of_not_lt (fun t => W.inside i j (by omega) e)
  · apply Nat.le_of_not_lt
    intro t
    apply W.away u (i+j) (n-j) (by omega)
    rw [show i+j+(n-j) = i+n by omega,(h i).2,e]

theorem girthEight (u : W.OpenPath) {n : Nat} (a : 0<n) (h : W.Period n) : 8≤n := by
  obtain ⟨j,l,r,_⟩ := W.lag u a h 0
  omega


def Shift (k : Nat) := ∀ i, W.t i=W.r (i+k)
theorem three (i : Nat) : W.s i ≠ W.r (i+3) := by
  intro e
  have l := W.walkS i
  rw [e] at l
  have h := G.unique (W.backR i) (W.walkR i) (G.sym (W.walkR (i+1))) l (W.walkR (i+2))
  exact W.backR (i+1) h

theorem persist (i : Nat) :
    W.live (i+4) (W.s i) ∧ W.live (i+2) (W.s i) := by
  have a := (W.step (i+1) (W.s i)).mpr (.inl ⟨W.ahead i,W.sep i⟩)
  have n : W.s i ≠ W.r (i+2) := by
    intro h
    have b := W.walkS i
    rw [h] at b
    exact G.tri (W.walkR i) b (W.walkR (i+1))
  have b := (W.step (i+2) (W.s i)).mpr (.inl ⟨a,n⟩)
  exact ⟨(W.step _ _).mpr (.inl ⟨b,W.three i⟩),a⟩

theorem restart (i k : Nat) (sh : W.Shift k) (h : W.live (i+k) (W.s i)) :
    W.s i=W.s (i+(k+1)) := by
  have u : W.s i ≠ W.t i := fun e => W.out i (e ▸ W.ls i)
  have v : W.s i ≠ W.t (i+2) := fun e => W.out (i+2) (e ▸ (W.persist i).2)
  have g := (W.step (i+k) (W.s i)).mpr (.inl ⟨h,by rw [←sh i];exact u⟩)
  have a := W.cross i
  rw [sh (i+1),show i+1+k=i+(k+1) by omega] at a
  apply (W.only (i+(k+1)) g (G.sym a)).resolve_left
  rw [show i+(k+1)+1=i+2+k by omega,←sh (i+2)]
  exact v

theorem fourLock (h : W.Shift 4) (i : Nat) : W.s i = W.s (i+5) :=
  W.restart i 4 h (W.persist i).1

theorem fiveLock (h : W.Shift 5) (i : Nat) : W.s (i+1) = W.s (i+7) := by
  have g : W.s (i+1) ≠ W.r (i+5) := by
    rw [←h i]
    intro e
    exact W.noEdge i (e ▸ W.walkS (i+1))
  exact W.restart (i+1) 5 h ((W.step _ _).mpr (.inl ⟨(W.persist (i+1)).1,g⟩))

theorem sNext (i : Nat) : W.s i ≠ W.s (i+1) := by
  intro e
  exact G.tri (W.walkR i) (W.walkS i) (e.symm ▸ W.walkS (i+1))
theorem sTwo (i : Nat) : W.s i ≠ W.s (i+2) := by
  intro e
  exact W.sep i (G.unique (W.backR i) (W.walkS i) (e.symm ▸ W.walkS (i+2))
    (W.walkR i) (G.sym (W.walkR (i+1))))

theorem noEight (u : W.OpenPath) (a : W.Period 8) : False := by
  have sh : W.Shift 4 := by
    intro i
    obtain ⟨j,p,q,e⟩ := W.lag u (by decide) a i
    rwa [show j=4 by omega] at e
  have v := (W.fourLock sh 0).trans (W.fourLock sh 5)
  exact W.sTwo 0 (v.trans (W.perS a 2))

theorem shortForces {n : Nat} (a : 0<n) (b : n≤8) (p : W.Period n) :
    ∃ i, G.A (W.r i) (W.t i) := by
  apply Classical.byContradiction
  intro h
  have o : W.OpenPath := fun i e => h ⟨i,e⟩
  have f := W.girthEight o a p
  have k : n=8 := by omega
  subst n
  exact W.noEight o p
theorem petersenOfShort {n : Nat} (a : 0<n) (b : n≤8) (p : W.Period n) : G.Petersen := by
  obtain ⟨i,h⟩ := W.shortForces a b p
  exact close (W.tile i) (W.flip i) h

theorem lagNine (u : W.OpenPath) (h : W.Period 9) : W.Shift 5 := by
  have opt : ∀ i, W.t i=W.r (i+4) ∨ W.t i=W.r (i+5) := by
    intro i
    obtain ⟨j,p,q,e⟩ := W.lag u (by decide) h i
    rcases (show j=4 ∨ j=5 by omega) with rfl|rfl
    · exact .inl e
    · exact .inr e
  have one : ∀ i, W.t i=W.r (i+4) → W.t (i+1)=W.r (i+5) := by
    intro i z
    rcases opt (i+1) with a|a
    · exact a
    have k := W.walkT i
    rw [z,a] at k
    exact False.elim (G.tri (W.walkR (i+4)) k (W.walkR (i+5)))
  have two : ∀ i, W.t i=W.r (i+5) → W.t (i+1)=W.r (i+6) := by
    intro i z
    rcases opt (i+1) with a|a
    · exact False.elim (G.ne (W.walkT i) (z.trans a.symm))
    · exact a
  rcases opt 0 with a|a
  · have sh : W.Shift 4 := by
      intro j
      induction j with
      | zero => exact a
      | succ i ih => exact one i ih
    have v := (W.fourLock sh 0).trans (W.fourLock sh 5)
    exact False.elim (W.sNext 0 (v.trans (W.perS h 1)))
  · intro j
    induction j with
    | zero => exact a
    | succ i ih => exact two i ih

theorem threeSpokes (u : W.OpenPath) (h : W.Period 9) (i : Nat) :
    W.s i = W.s (i+3) := by
  have a := W.fiveLock (W.lagNine u h) (i+2)
  exact (a.trans (W.perS h i)).symm


theorem earlier {x : V} (j : Nat) (h : W.live (j+1) x) (n : W.t j ≠ x) : W.live j x :=
  ((W.step j x).mp h).resolve_right (Ne.symm n) |>.1
theorem window (i : Nat) : W.live (i+1) (W.r (i+3)) ∧ W.live (i+1) (W.r (i+4)) := by
  have v := W.earlier (i+2) (W.look (i+3)) (W.inside (i+2) 2 (by decide))
  exact ⟨W.earlier (i+1) (W.look (i+2)) (W.inside (i+1) 2 (by decide)),
         W.earlier (i+1) v (W.inside (i+1) 3 (by decide))⟩
theorem frameEdge {i k : Nat} {u v : Slot}
    (x : W.q k u=W.r i) (y : W.q k v=W.r (i+1)) : E u v := by
  apply ((W.tile k).edge _ _).mp
  rw [x,y];exact W.walkR i

theorem slotsNine : ∀ a b : Slot, E 0 a → E a b → E b 7 → a≠6 → b≠0 → a≠7 →
    a=5 ∧ b=4 := by decide +kernel
theorem slotsSix : ∀ a b c : Slot, E 0 a → E a b → E b c → E c 7 →
    a≠6 → b≠0 → c≠a → b≠7 → False := by decide +kernel

theorem spine (sh : W.Shift 5) (i : Nat) :
    W.q (i+1) 5=W.r (i+3) ∧ W.q (i+1) 4=W.r (i+4) := by
  obtain ⟨⟨a,j⟩,⟨b,k⟩⟩ := W.window i
  have l : W.q (i+1) 7=W.r (i+5) := (W.enter i).trans (sh i)
  have m := (W.rn (i+1)).symm
  have f := slotsNine a b (W.frameEdge m j) (W.frameEdge j k) (W.frameEdge k l)
    (by rintro rfl;exact W.backR (i+1) j)
    (by rintro rfl;exact W.backR (i+2) (m.symm.trans k))
    (by rintro rfl;exact W.backR (i+3) (j.symm.trans l))
  rw [←f.1,←f.2];exact ⟨j,k⟩

theorem noSix (sh : W.Shift 6) : False := by
  obtain ⟨⟨a,j⟩,⟨b,k⟩⟩ := W.window 0
  have e := W.earlier 3 (W.look 4) (W.inside 3 2 (by decide))
  have f := W.earlier 2 e (W.inside 2 3 (by decide))
  have g : W.t 1 ≠ W.r 5 := by rw [sh 1];exact Ne.symm (W.backR 5)
  obtain ⟨c,h⟩ := W.earlier 1 f g
  have l : W.q 1 7=W.r 6 := (W.enter 0).trans (sh 0)
  have m := (W.rn 1).symm
  exact slotsSix a b c (W.frameEdge m j) (W.frameEdge j k) (W.frameEdge k h) (W.frameEdge h l)
    (by rintro rfl;exact W.backR 1 j)
    (by rintro rfl;exact W.backR 2 (m.symm.trans k))
    (by rintro rfl;exact W.backR 3 (j.symm.trans h))
    (by rintro rfl;exact W.backR 4 (k.symm.trans l))

theorem arm (sh : W.Shift 5) (i : Nat) : W.q (i+1) 1=W.s (i+2) := by
  have n : W.t (i+1) ≠ W.s (i+2) := fun e => W.noEdge (i+1) (e.symm ▸ W.walkS (i+2))
  obtain ⟨b,m⟩ := W.earlier (i+1) (W.ls (i+2)) n
  have a : E 0 b := by
    apply ((W.tile (i+1)).edge _ _).mp
    rw [m,←W.rn];exact W.walkS _
  have t : b=1 ∨ b=5 ∨ b=6 := (by decide +kernel :
    ∀ j : Slot, E 0 j → j=1 ∨ j=5 ∨ j=6) b a
  rcases t with rfl|rfl|rfl
  · exact m
  · exact False.elim (W.sep (i+2) (m.symm.trans (W.spine sh i).1))
  · exact False.elim (W.gone (i+1) (show W.live (i+2) (W.q (i+1) 6) by rw [m];exact W.ls (i+2)))

theorem claw (u : W.OpenPath) (h : W.Period 9) :
    ∃ x, ∀ i, G.A x (W.s i) := by
  have m := W.arm (W.lagNine u h) 0
  have a : G.A (W.q 1 2) (W.s 0) := by
    rw [show W.s 0=W.q 1 8 from (W.third 0).symm]
    exact ((W.tile 1).edge 2 8).mpr (by decide)
  have b : G.A (W.q 1 2) (W.s 1) := ((W.tile 1).edge 2 3).mpr (by decide)
  have c : G.A (W.q 1 2) (W.s 2) := by
    rw [show W.s 2=W.q 1 1 from m.symm]
    exact ((W.tile 1).edge 2 1).mpr (by decide)
  refine ⟨W.q 1 2,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | j+3 => rw [← W.threeSpokes u h j];exact ih j (by omega)

theorem rThree (i : Nat) : W.r i ≠ W.r (i+3) := by
  intro e
  exact G.tri (W.walkR i) (e.symm ▸ G.sym (W.walkR (i+2))) (W.walkR (i+1))
theorem rFour (i : Nat) : W.r i ≠ W.r (i+4) := by
  intro e
  exact W.backR (i+1) (G.unique (W.backR i) (W.walkR i) (G.sym (W.walkR (i+1)))
    (e.symm ▸ G.sym (W.walkR (i+3))) (W.walkR (i+2)))
theorem rApart (i d : Nat) (a : 0<d) (b : d≤4) : W.r i≠W.r (i+d) := by
  match d with
  | 0 => omega
  | 1 => exact G.ne (W.walkR i)
  | 2 => exact W.backR i
  | 3 => exact W.rThree i
  | 4 => exact W.rFour i
  | _+5 => omega
theorem nineDistinct (h : W.Period 9) (i j : Nat) (l : i<j) (r : j<i+9) : W.r i≠W.r j := by
  by_cases a : j≤i+4
  · have u := W.rApart i (j-i) (by omega) (by omega)
    rwa [show i+(j-i)=j by omega] at u
  · have u := W.rApart j (i+9-j) (by omega) (by omega)
    rw [show j+(i+9-j)=i+9 by omega,W.perR h] at u
    exact Ne.symm u

theorem noJump (i d : Nat) (a : 2≤d) (b : d≤3) : ¬G.A (W.r i) (W.r (i+d)) := by
  intro e
  rcases (show d=2 ∨ d=3 by omega) with rfl|rfl
  · exact G.tri (W.walkR i) e (W.walkR (i+1))
  · exact W.backR (i+1) (G.unique (W.backR i) (W.walkR i) (G.sym (W.walkR (i+1)))
      e (W.walkR (i+2)))
theorem lagTen (u : W.OpenPath) (h : W.Period 10) : W.Shift 4 := by
  let p := fun i => W.lag u (by decide) h i
  let d : Nat → Nat := fun i => Classical.choose (p i)
  have a : ∀ i, 4≤d i ∧ d i + 4≤10 ∧ W.t i=W.r (i+d i) :=
    fun i => Classical.choose_spec (p i)
  have down (i : Nat) : d (i+1) ≤ d i := by
    have l := a i
    have r := a (i+1)
    apply Nat.le_of_not_lt
    intro e
    have t := W.walkT i
    rw [l.2.2,r.2.2] at t
    apply W.noJump (i+d i) (d (i+1)+1-d i) (by omega) (by omega)
    rwa [show i+d i+(d (i+1)+1-d i)=i+1+d (i+1) by omega]
  have flat (i : Nat) : d (i+1)=d i := by
    have m (k : Nat) : d (i+1+k)≤d (i+1) := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans (down _) ih
    have k : d (i+10)≤d (i+1) := m 9
    have b := down i
    have l := a i
    have r := a (i+10)
    apply Classical.byContradiction
    intro bad
    have z := r.2.2
    rw [(h i).2,l.2.2,show i+10+d (i+10)=i+d (i+10)+10 by omega,W.perR h] at z
    apply W.rApart (i+d (i+10)) (d i-d (i+10)) (by omega) (by omega)
    rw [show i+d (i+10)+(d i-d (i+10))=i+d i by omega,z]
  have same : W.Shift (d 0) := by
    intro i
    have e : d i=d 0 := by
      induction i with
      | zero => rfl
      | succ j ih => exact (flat j).trans ih
    exact e ▸ (a i).2.2
  have l := a 0
  rcases (show d 0=4 ∨ d 0=5 ∨ d 0=6 by omega) with e|e|e
  · rwa [e] at same
  · rw [e] at same
    have z := (W.fiveLock same 0).trans (W.fiveLock same 6)
    exact False.elim (W.sTwo 1 (z.trans (W.perS h 3)))
  · rw [e] at same
    exact False.elim (W.noSix same)
theorem tenDistinct (u : W.OpenPath) (h : W.Period 10) (i j : Nat)
    (l : i<j) (r : j<i+10) : W.r i≠W.r j := by
  by_cases a : j≤i+4
  · have v := W.rApart i (j-i) (by omega) (by omega)
    rwa [show i+(j-i)=j by omega] at v
  by_cases b : j=i+5
  · subst j
    rw [show i+5=i+1+4 by omega,← W.lagTen u h (i+1)]
    exact W.away u i 1 (by decide)
  have v := W.rApart j (i+10-j) (by omega) (by omega)
  rw [show j+(i+10-j)=i+10 by omega,W.perR h] at v
  exact Ne.symm v
theorem spineTen (sh : W.Shift 4) (i : Nat) :
    W.q (i+1) 1=W.r (i+3) ∧ W.q (i+1) 7=W.r (i+4) := by
  obtain ⟨a,j⟩ := (W.window i).1
  have l : W.q (i+1) 7=W.r (i+4) := (W.enter i).trans (sh i)
  have k := (by decide +kernel : ∀ b : Slot, E 0 b → E b 7 → b=1) a
    (W.frameEdge (W.rn (i+1)).symm j) (W.frameEdge j l)
  rw [←k];exact ⟨j,l⟩

end Walk
end Geometry

-- The common coordinate is fixed by the three matchings from A.
-- The track is oriented by f = B to C. Further maps are g = C to D,
-- h = D to B. Use a predicate S so no preservation off the orbit is needed.
section Route
variable {X : Type} {S : X → Prop} {f g h : X → X}
structure Routes (S : X → Prop) (f g h : X → X) : Prop where
  stable : ∀ x, S x → S (f x)
  ab : ∀ x, S x → h (f x)=x ∨ h x=f x
  ac : ∀ x, S x → g (f x)=x ∨ g x=f x
  forbidAB : ∀ x, S x → h (f x)≠x
  forbidAC : ∀ x, S x → g (f x)≠x
  tri : ∀ x, S x → h (g (f x))≠x
  one : ∀ x, S x → f x≠x
  two : ∀ x, S x → f (f x)≠x
theorem rotate (r : Routes S f g h) {x : X} (u : S x) :
    h (g (f x))=f (f (f x)) := by
  have a := r.stable x u
  have b := r.stable _ a
  rw [(r.ac _ a).resolve_left (r.forbidAC _ a),(r.ab _ b).resolve_left (r.forbidAB _ b)]
theorem fourPoints (r : Routes S f g h) {x : X} (u : S x) :
    x≠f x ∧ x≠f (f x) ∧ x≠f (f (f x)) ∧ f x≠f (f x) ∧
    f x≠f (f (f x)) ∧ f (f x)≠f (f (f x)) := by
  have a := r.stable x u
  have b := r.stable _ a
  have t := r.tri x u
  rw [rotate r u] at t
  exact ⟨Ne.symm (r.one x u),Ne.symm (r.two x u),Ne.symm t,Ne.symm (r.one _ a),
    Ne.symm (r.two _ a),Ne.symm (r.one _ b)⟩
theorem orderFour (r : Routes S f g h)
    (bc : ∀ x, S x → h (g (f x))=f x ∨ h (g (f (f x)))=x)
    (noSquare : ∀ x, S x → h (g (f x))≠f x) {x : X} (u : S x) :
    f (f (f (f x)))=x :=
  (rotate r (r.stable x u)).symm.trans ((bc x u).resolve_left (noSquare x u))
end Route

-- Recover the inverse transitions directly from three two-edge paths
-- supplied by the fourth branch. Here D is the parent, d its labels.
section Matching
variable {X Y : Type} {G : Geometry Y}
structure Matching (G : Geometry Y) (D : Y) (a b c d : X → Y)
    (f g h : X → X) : Prop where
  distinct : ∀ x, D≠a x ∧ D≠b x ∧ D≠c x
  da : ∀ x, G.A D (d x)
  ad : ∀ x, G.A (a x) (d x)
  bc : ∀ x, G.A (b x) (c (f x))
  cd : ∀ x, G.A (c x) (d (g x))
  db : ∀ x, G.A (d x) (b (h x))
  dInj : ∀ {x y}, d x=d y → x=y
  -- Unique partners in B when the D label is fixed.
  bUnique : ∀ x y, G.A (d x) (b y) → h x=y

variable {D : Y} {a b c d : X → Y} {f g h : X → X} {S : X → Prop}
def joins (G : Geometry Y) (D u v : Y) : Prop :=
  ∃ t, G.A D t ∧ G.A u t ∧ G.A v t

theorem recoverAB (m : Matching G D a b c d f g h) {x : X}
    (e : joins G D (a x) (b (f x))) : h x=f x := by
  obtain ⟨t,r,s,w⟩ := e
  have k := G.unique (m.distinct x).1 r s (m.da x) (m.ad x)
  exact m.bUnique _ _ (G.sym (k ▸ w))
theorem recoverAC (m : Matching G D a b c d f g h) {x : X}
    (e : joins G D (c x) (a (f x))) : g x=f x := by
  obtain ⟨t,r,s,w⟩ := e
  have k := G.unique (m.distinct x).2.2 r s (m.da _) (m.cd x)
  have j := G.unique (m.distinct (f x)).1 r w (m.da _) (m.ad _)
  exact m.dInj (k.symm.trans j)
theorem recoverBC (m : Matching G D a b c d f g h) {x : X}
    (e : joins G D (b x) (c (f (f x)))) : h (g (f (f x)))=x := by
  obtain ⟨t,r,s,w⟩ := e
  have k := G.unique (m.distinct (f (f x))).2.2 r w (m.da _) (m.cd _)
  exact m.bUnique _ _ (G.sym (k ▸ s))

theorem fromGeometry (m : Matching G D a b c d f g h)
    (st : ∀ x, S x → S (f x))
    (ab : ∀ x, S x → joins G D (a x) (b (f x)))
    (ac : ∀ x, S x → joins G D (c x) (a (f x)))
    (one : ∀ x, S x → f x≠x) (two : ∀ x, S x → f (f x)≠x) :
    Routes S f g h := by
  have l : ∀ x, S x → h x=f x := fun x e => recoverAB m (ab x e)
  have k : ∀ x, S x → g x=f x := fun x e => recoverAC m (ac x e)
  refine ⟨st,fun x e => .inr (l x e),fun x e => .inr (k x e),?_,?_,?_,one,two⟩
  · intro x e;rw [l _ (st x e)];exact two x e
  · intro x e;rw [k _ (st x e)];exact two x e
  · intro x _ z
    have r := m.db (g (f x))
    rw [z] at r
    exact G.tri (m.bc x) (G.sym r) (m.cd _)
theorem geometricOrderFour (m : Matching G D a b c d f g h)
    (st : ∀ x, S x → S (f x))
    (ab : ∀ x, S x → joins G D (a x) (b (f x)))
    (ac : ∀ x, S x → joins G D (c x) (a (f x)))
    (bc : ∀ x, S x → joins G D (b x) (c (f (f x))))
    (one : ∀ x, S x → f x≠x) (two : ∀ x, S x → f (f x)≠x)
    {x : X} (e : S x) : f (f (f (f x)))=x := by
  have r := fromGeometry m st ab ac one two
  exact (rotate r (st x e)).symm.trans (recoverBC m (bc x e))
end Matching

abbrev Pos := Fin 21
def near : Pos → List Pos
  | 0 => [1, 2, 3, 4]
  | 1 => [0, 5, 6, 7, 8]
  | 2 => [0, 9, 10, 11, 12]
  | 3 => [0, 13, 14, 15, 16]
  | 4 => [0, 17, 18, 19, 20]
  | 5 => [1, 9, 13, 17]
  | 6 => [1, 10, 14, 18]
  | 7 => [1, 11, 15, 19]
  | 8 => [1, 12, 16, 20]
  | 9 => [2, 5, 14, 20]
  | 10 => [2, 6, 15, 17]
  | 11 => [2, 7, 16, 18]
  | 12 => [2, 8, 13, 19]
  | 13 => [3, 5, 12, 18]
  | 14 => [3, 6, 9, 19]
  | 15 => [3, 7, 10, 20]
  | 16 => [3, 8, 11, 17]
  | 17 => [4, 5, 10, 16]
  | 18 => [4, 6, 11, 13]
  | 19 => [4, 7, 12, 14]
  | _ => [4, 8, 9, 15]
def far : Pos → List Pos
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => [11, 15, 19]
  | 6 => [12, 16, 20]
  | 7 => [9, 13, 17]
  | 8 => [10, 14, 18]
  | 9 => [7, 16, 18]
  | 10 => [8, 13, 19]
  | 11 => [5, 14, 20]
  | 12 => [6, 15, 17]
  | 13 => [7, 10, 20]
  | 14 => [8, 11, 17]
  | 15 => [5, 12, 18]
  | 16 => [6, 9, 19]
  | 17 => [7, 12, 14]
  | 18 => [8, 9, 15]
  | 19 => [5, 10, 16]
  | _ => [6, 11, 13]

theorem distanceTable : ∀ i j : Pos, i=j ∨ j ∈ near i ∨
    (near i).any (fun k => (near j).contains k) = true ∨ j ∈ far i := by decide +kernel
theorem farTable : ∀ i : Pos, (far i).all (fun j =>
    (far i).all (fun k => !(far j).contains k)) = true := by decide +kernel
theorem farTriangle {i j k : Pos} (a : j∈far i) (b : k∈far i) (c : k∈far j) : False := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp (farTable i) j a) k b
  simp [c] at e
variable {V' : Type} {H : Geometry V'} {p : Pos → V'} {u : V'}
structure Shell (H : Geometry V') (p : Pos → V') : Prop where
  inj : ∀ {i j}, p i=p j → i=j
  edges : ∀ i j, j∈near i → H.A (p i) (p j)
theorem contacts (z : Shell H p) (out : ∀ i, u≠p i)
    {i j : Pos} (d : i≠j) (a : H.A u (p i)) (b : H.A u (p j)) : j∈far i := by
  rcases distanceTable i j with e|e|e|e
  · exact False.elim (d e)
  · exact False.elim (H.tri a b (z.edges i j e))
  · obtain ⟨k,r,s⟩ := List.any_eq_true.mp e
    have h : k ∈ near j := by simpa using s
    exact False.elim (out k (H.unique (fun q => d (z.inj q)) (H.sym a) (H.sym b)
      (z.edges i k r) (z.edges j k h)))
  · exact e
theorem outsideTwo (z : Shell H p) (out : ∀ i, u≠p i)
    {i j k : Pos} (a : H.A u (p i)) (b : H.A u (p j)) (c : H.A u (p k)) :
    i=j ∨ i=k ∨ j=k := by
  by_cases d : i=j
  · exact .inl d
  by_cases e : i=k
  · exact .inr (.inl e)
  by_cases f : j=k
  · exact .inr (.inr f)
  exact False.elim (farTriangle (contacts z out d a b) (contacts z out e a c) (contacts z out f b c))

-- Integer steps of the support count. Parameters count unlabelled tracks
-- with multiplicities given by their lengths divided by three.
theorem lowWeight (faces weight : Nat) (inc : 4 ≤ faces) (period : 4*faces ≤ weight) :
    16 ≤ weight := by omega
theorem highWeight (degree faces pairs weight : Nat)
    (d : 5 ≤ degree) (links : 3*degree ≤ 2*pairs) (twice : 2*pairs ≤ 3*faces)
    (sum : 3*faces ≤ weight) (parity : 2 ∣ weight)
    (star : 3*faces < 4*degree → 3*faces+1 ≤ weight) : 20 ≤ weight := by omega

-- A graph of minimum degree two on seven points, with independent
-- degree-two vertices, would have to be (2,3)-biregular at equality.
theorem outsideSeven (a b : Nat) (pop : a+b=7) (bal : 2*a=3*b) : False := by omega

theorem packing (a b m : Nat) (s : 29≤a+b)
    (others : 3*m+1≤b) (inc : 4*a ≤ b*m) : 15≤b := by
  apply Nat.le_of_not_lt
  intro e
  have f := Nat.mul_le_mul (show b≤14 by omega) (show m≤4 by omega)
  omega
theorem componentBound (n a b : Nat)
    (mass : 16*a + 20*b ≤ 2*n)
    (plain : a=0 → 27≤b) (low : 0<a → 29≤a+b ∧ 15≤b)
    (even : 2 ∣ n) (pent : 5 ∣ 6*n) : 270≤n := by omega
theorem petersenBudget (components copies : Nat)
    (split : copies≤components)
    (bound : 270*(components-copies)+10*copies ≤ 2662660000) :
    270*components ≤ 2662660000 + 260*copies := by omega
theorem positive (components copies : Nat)
    (bd : 270*components ≤ 2662660000 + 260*copies)
    (many : 9861704 ≤ components) : 1 ≤ copies := by omega
theorem constants : 3250*57=92625*2 ∧ 56*56*55=86240*2 ∧
    92625*86240=3*2662660000 ∧ 270*9861703+190=2662660000 := by decide

end S872

#print axioms S872.Geometry.ne
#print axioms S872.Geometry.slotFacts
#print axioms S872.Geometry.getFlip
#print axioms S872.Geometry.uniqueFlip
#print axioms S872.Geometry.fresh
#print axioms S872.Geometry.onlyTips
#print axioms S872.Geometry.close
#print axioms S872.Geometry.turnTile
#print axioms S872.Geometry.fourthBranch
#print axioms S872.Geometry.Walk.perR
#print axioms S872.Geometry.Walk.perS
#print axioms S872.Geometry.Walk.step
#print axioms S872.Geometry.Walk.out
#print axioms S872.Geometry.Walk.gone
#print axioms S872.Geometry.Walk.lr
#print axioms S872.Geometry.Walk.ls
#print axioms S872.Geometry.Walk.rn
#print axioms S872.Geometry.Walk.look
#print axioms S872.Geometry.Walk.ahead
#print axioms S872.Geometry.Walk.arrive
#print axioms S872.Geometry.Walk.walkR
#print axioms S872.Geometry.Walk.walkS
#print axioms S872.Geometry.Walk.walkT
#print axioms S872.Geometry.Walk.cross
#print axioms S872.Geometry.Walk.only
#print axioms S872.Geometry.Walk.sep
#print axioms S872.Geometry.Walk.noCommon
#print axioms S872.Geometry.Walk.noEdge
#print axioms S872.Geometry.Walk.backR
#print axioms S872.Geometry.Walk.backT
#print axioms S872.Geometry.Walk.absentImpliesOpen
#print axioms S872.Geometry.Walk.away
#print axioms S872.Geometry.Walk.inside
#print axioms S872.Geometry.Walk.removal
#print axioms S872.Geometry.Walk.lag
#print axioms S872.Geometry.Walk.girthEight
#print axioms S872.Geometry.Walk.three
#print axioms S872.Geometry.Walk.persist
#print axioms S872.Geometry.Walk.restart
#print axioms S872.Geometry.Walk.fourLock
#print axioms S872.Geometry.Walk.fiveLock
#print axioms S872.Geometry.Walk.sNext
#print axioms S872.Geometry.Walk.sTwo
#print axioms S872.Geometry.Walk.noEight
#print axioms S872.Geometry.Walk.shortForces
#print axioms S872.Geometry.Walk.petersenOfShort
#print axioms S872.Geometry.Walk.lagNine
#print axioms S872.Geometry.Walk.threeSpokes
#print axioms S872.Geometry.Walk.earlier
#print axioms S872.Geometry.Walk.window
#print axioms S872.Geometry.Walk.frameEdge
#print axioms S872.Geometry.Walk.slotsNine
#print axioms S872.Geometry.Walk.slotsSix
#print axioms S872.Geometry.Walk.spine
#print axioms S872.Geometry.Walk.noSix
#print axioms S872.Geometry.Walk.arm
#print axioms S872.Geometry.Walk.claw
#print axioms S872.Geometry.Walk.rThree
#print axioms S872.Geometry.Walk.rFour
#print axioms S872.Geometry.Walk.rApart
#print axioms S872.Geometry.Walk.nineDistinct
#print axioms S872.Geometry.Walk.noJump
#print axioms S872.Geometry.Walk.lagTen
#print axioms S872.Geometry.Walk.tenDistinct
#print axioms S872.Geometry.Walk.spineTen
#print axioms S872.rotate
#print axioms S872.fourPoints
#print axioms S872.orderFour
#print axioms S872.recoverAB
#print axioms S872.recoverAC
#print axioms S872.recoverBC
#print axioms S872.fromGeometry
#print axioms S872.geometricOrderFour
#print axioms S872.distanceTable
#print axioms S872.farTable
#print axioms S872.farTriangle
#print axioms S872.contacts
#print axioms S872.outsideTwo
#print axioms S872.lowWeight
#print axioms S872.highWeight
#print axioms S872.outsideSeven
#print axioms S872.packing
#print axioms S872.componentBound
#print axioms S872.petersenBudget
#print axioms S872.positive
#print axioms S872.constants
