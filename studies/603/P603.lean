import Boundary603
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q603
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength Split601 Tensor602 Column602 Packing603 Boundary603
def Atom (G : Graph V) (z : V → Zone) (a : V → Int) :=
  Stable G z a ∧ ∀ b, Stable G z b → Q601.Sub b a → b=(fun _ => 0) ∨ b=a
def HasAtom (G : Graph V) (z : V → Zone) (i : I) (k : Int) :=
  ∃ a, Atom G z a ∧ Q601.Sub a (W z i) ∧ S G.vs a=k

theorem noMass (G : Graph V) (t : Bit a) (h : S G.vs a=0) : a=(fun _ => 0) := by
  funext x;exact vanish G.vs _ (fun y => by have := t y;omega) h x (G.all x)
theorem equalMass (G : Graph V) (r : Q601.Sub b a) (h : S G.vs a=S G.vs b) : b=a := by
  funext x
  have t (y : V) : 0≤a y-b y := by have := r y;omega
  have u := vanish G.vs _ t (by rw [sub,h];omega) x (G.all x);omega
theorem complement (s : Stable G z a) (t : Stable G z b) (r : Q601.Sub b a) :
    Stable G z (fun x => a x-b x) := by
  refine ⟨?_,?_,?_⟩
  · intro x;dsimp only;have := r x;have := s.1 x;have := t.1 x;omega
  · intro x;dsimp only;have := t.1 x;have := s.2.1 x;omega
  intro x e;simp only [minusA,s.2.2 x e,t.2.2 x e];omega
theorem proper (H : Painted G z) (_s : Stable G z a) (t : Stable G z b) (r : Q601.Sub b a)
    (h : b≠fun _ => 0) (q : b≠a) : ∃ m, 0<m ∧ 5*m<S G.vs a ∧ S G.vs b=5*m := by
  obtain ⟨m,k,_⟩ := valency H t
  have u := mono G.vs r;have v := pos G.vs b (fun y => by have := t.1 y;omega)
  have w : S G.vs b≠0 := fun e => h (noMass G t.1 e)
  have g : S G.vs a≠S G.vs b := fun e => q (equalMass G r e)
  exact ⟨m,by omega,by omega,k⟩
theorem atomFive (H : Painted G z) (s : Stable G z a) (k : S G.vs a=5) :
    Atom G z a := by
  refine ⟨s,?_⟩;intro b t r
  by_cases h : b=(fun _ => 0)
  · exact Or.inl h
  right;apply Classical.byContradiction;intro q
  obtain ⟨m,u,v,_⟩ := proper H s t r h q;omega
theorem atomFifteen (H : Painted G z) (s : Stable G z a) (k : S G.vs a=15)
    (x : V) (n : a x=0) (p : A G a x=5) : Atom G z a := by
  refine ⟨s,?_⟩;intro b t r
  by_cases h : b=(fun _ => 0)
  · exact Or.inl h
  right;apply Classical.byContradiction;intro q
  obtain ⟨m,u,v,w⟩ := proper H s t r h q
  have g : b x=0 := by have := t.1 x;have := r x;omega
  have d := Packing603.packing t x g
  have e := Packing603.packing (complement s t r) x (by omega)
  rw [sub,minusA] at e;omega
omit [DecidableEq V] in
theorem subOld (z z' : V → Zone) (i j : I) : Q601.Sub (part z z' i j) (W z i) := by
  intro x;unfold part meet W ind;split <;> split <;> decide
omit [DecidableEq V] in
theorem subNew (z z' : V → Zone) (i j : I) : Q601.Sub (part z z' i j) (W z' j) := by
  intro x;unfold part meet W ind;split <;> split <;> decide

variable (p : Pair G z z')
include p
theorem atOneCell (i j : I) (e : cell G z z' i j=1) :
    HasAtom G z i 5 := by
  have h := totalPart p i j;rw [e] at h
  exact ⟨_,atomFive p.H (stablePart p i j) (by omega),subOld z z' i j,by omega⟩
theorem atThreeCell (i j : I) (e : cell G z z' i j=3) (u : 0<overlap G z z' i j) :
    HasAtom G z i 15 := by
  obtain ⟨x,h⟩ := existsBit G _ (capBit z z' i j) u
  have a := totalPart p i j;rw [e] at a
  have g := inside p i j x h
  exact ⟨_,atomFifteen p.H (stablePart p i j) (by omega) x g.1 g.2,subOld z z' i j,by omega⟩
theorem fork : M G z'≤415 ∨ M G z'=450 ∨ M G z'=550 := by
  by_cases h : M G z'≤415
  · exact Or.inl h
  exact Or.inr (Boundary603.dichotomy p (by omega))
theorem at450 (e : M G z'=450) :
    active G z z'=2 ∧ dot G (B z) (B z')=450 ∧ (∀ x, B z' x≤B z x) ∧
    (∀ i, missed G z z' i≠0 → HasAtom G z i 5) := by
  obtain ⟨k,u⟩ := preserved p (by omega)
  refine ⟨Q602.partialExact p k u e.symm,overlapOnly p e.symm,contained p (by omega),?_⟩
  intro i t
  obtain ⟨j,w⟩ := Q602.partialUnit p k u e.symm i t
  exact atOneCell p i j w
theorem twoFive (e : M G z'=450) :
    ∃ i l, i≠l ∧ HasAtom G z i 5 ∧ HasAtom G z l 5 := by
  obtain ⟨k,u⟩ := preserved p (by omega)
  have n : ∃ i, missed G z z' i≠0 := by
    apply Classical.byContradiction;intro h
    have q (i : I) : missed G z z' i=0 := by
      by_cases v : missed G z z' i=0
      · exact v
      exact False.elim (h ⟨i,v⟩)
    have b := Q602.partialEq p k u;rw [funext q] at b;simp [five] at b;omega
  obtain ⟨i,h⟩ := n
  obtain ⟨j,b⟩ := nearTen p ⟨by omega,k,u⟩ i h
  obtain ⟨l,w,v⟩ := nearOther p ⟨by omega,k,u⟩ i j (by omega) (by omega)
  exact ⟨i,l,Ne.symm w,(at450 p e).2.2.2 i h,atOneCell p l j (by omega)⟩


omit p in
theorem oneWitness (v : I → Int) (g : Int) (s : five v=11) (w : Paid v g)
    (u : ∀ k, 1≤v k) (i : I) (e : v i=1) : 46≤Tensor602.dist v-g := by
  by_cases a : ∃ l, i≠l ∧ v l=1
  · obtain ⟨l,t,b⟩ := a
    have k := w i l t;rw [e,b] at k;have := dist68 v s u;omega
  have f (l : I) : 2-(if l=i then 1 else 0)≤v l := by
    split
    · next q => rw [q,e];decide
    next q =>
      have k : v l≠1 := fun y => a ⟨l,Ne.symm q,y⟩
      have := u l;omega
  have b (l : I) : v l≤4 := by
    have k := f 0;have k := f 1;have k := f 2;have k := f 3;have k := f 4
    unfold five at s
    rcases cases5 i with y|y|y|y|y <;> rcases cases5 l with d|d|d|d|d <;>
      subst i <;> subst l <;> simp at * <;> omega
  have t (l : I) : 6*v l+4≤v l*(11-v l) := by
    have := b l;have := u l
    have m : v l=1 ∨ v l=2 ∨ v l=3 ∨ v l=4 := by omega
    rcases m with k|k|k|k <;> rw [k] <;> decide
  have k := sum5 _ _ t;have := oneCap _ _ s w i e
  simp only [Tensor602.dist,five] at k s ⊢;omega

theorem lowColumn (j : I) (u : Split (col G z z' j)) (e : delta G z' j<44) :
    Regular (col G z z' j) := by
  have h (i : I) : 1≤cell G z z' i j := by
    have b := (allCell p i j).2.1
    by_cases y : cell G z z' i j=0
    · have := atZero p j i u y;omega
    omega
  apply regular _ (colSum p j);intro i
  by_cases a : cell G z z' i j=1
  · have b := oneWitness (col G z z' j) _ (colSum p j) (paidCol p j) h i a
    have k := sum5 _ _ (fun r => excNN p r j)
    rw [colAccount p] at e;unfold Tensor602.cost at e
    simp only [five] at k e;omega
  have := h i;omega
theorem regularBand (h : 401≤M G z') (k : M G z'≤415) (j : I) :
    Regular (col G z z' j) := by
  have f := dense p h k
  apply lowColumn p j (splitCol p f j)
  apply Classical.byContradiction;intro e
  have m (i : I) : 27+(if i=j then 17 else 0)≤delta G z' i := by
    split
    · next v => rw [v];omega
    · have := delta27 p f i;omega
  have b := sum5 _ _ m;have a := unit5 j 17
  simp only [five,M,delta] at h b a;omega
theorem regularRows (h : 401≤M G z') (k : M G z'≤415) (i : I) :
    Regular (cell G z z' i) := fun j => regularBand p h k j i
theorem singleCell (h : 401≤M G z') (k : M G z'≤415) (i j : I) (e : cell G z z' i j=3) :
    five (fun l => overlap G z z' l j)=overlap G z z' i j := by
  apply single;intro l w
  have a := regularBand p h k j
  obtain ⟨m,b,t⟩ := uniqueBig _ (colSum p j) a
  have y : i=m := by
    by_cases u : i=m
    · exact u
    have := t i u;omega
  have d := t l (by rw [←y];exact w)
  exact forbidden p l j (by omega)
theorem bandBlock (h : 401≤M G z') (k : M G z'≤415) (i j : I) (e : cell G z z' i j=3) :
    S G.vs (P z' j)=overlap G z z' i j+gain G z z' j := by
  rw [colTotal p,singleCell p h k i j e]
theorem bandCap (h : 401≤M G z') (k : M G z'≤415) (j : I) : S G.vs (P z' j)≤83 := by
  have := delta27 p (dense p h k) j;unfold delta at this;omega
theorem forcedAtom (h : 401≤M G z') (k : M G z'≤415) (i j : I)
    (e : cell G z z' i j=3) (b : 80<S G.vs (P z' j)) : HasAtom G z i 15 := by
  apply atThreeCell p i j e
  have := gainBound p j;rw [bandBlock p h k i j e] at b;omega
theorem bandLaw (h : 401≤M G z') (k : M G z'≤415) (i : I) :
    ∃ j, cell G z z' i j=3 ∧ ∀ l, l≠j → cell G z z' i l=2 :=
  uniqueBig _ (rowSum p i) (regularRows p h k i)
theorem allAtoms (m : 413≤M G z') (k : M G z'≤415) (i : I) : HasAtom G z i 15 := by
  have h : 401≤M G z' := by omega
  obtain ⟨j,e,_⟩ := bandLaw p h k i
  apply forcedAtom p h k i j e
  have w := bandCap p h k 0;have w := bandCap p h k 1;have w := bandCap p h k 2
  have w := bandCap p h k 3;have w := bandCap p h k 4
  simp only [M,five] at m
  rcases cases5 j with b|b|b|b|b <;> subst j <;> omega


theorem anyAtom (m : 401≤M G z') (k : M G z'≤415) : ∃ i, HasAtom G z i 15 := by
  have v : ∃ j, 80<S G.vs (P z' j) := by
    apply Classical.byContradiction;intro t
    have a (j : I) : S G.vs (P z' j)≤80 := by
      have w : ¬80<S G.vs (P z' j) := fun y => t ⟨j,y⟩;omega
    have := sum5 _ _ a;simp only [M,five] at m this;omega
  obtain ⟨j,t⟩ := v
  obtain ⟨i,b,_⟩ := uniqueBig _ (colSum p j) (regularBand p m k j)
  exact ⟨i,forcedAtom p m k i j b t⟩
theorem capByComponents (a : ¬∃ i l, i≠l ∧ HasAtom G z i 5 ∧ HasAtom G z l 5)
    (b : ¬∃ i, HasAtom G z i 15) : M G z'≤400 ∨ M G z'=550 := by
  rcases fork p with h|h|h
  · by_cases w : M G z'≤400
    · exact Or.inl w
    exact False.elim (b (anyAtom p (by omega) h))
  · exact False.elim (a (twoFive p h))
  exact Or.inr h
theorem rigidityByComponents (a : ¬∃ i l, i≠l ∧ HasAtom G z i 5 ∧ HasAtom G z l 5)
    (b : ¬∃ i, HasAtom G z i 15) (m : 401≤M G z') :
    M G z'=550 ∧ B z=B z' ∧ Nonempty (Relabel z z') := by
  have := capByComponents p a b;exact Q602.restore451 p (by omega)
omit p in
theorem localFork (H : LocalData G z) (J : LocalData G z') (h : C z=C z') (r : 536≤M G z) :
    M G z'≤415 ∨ M G z'=450 ∨ M G z'=550 :=
  fork (G:=G) (z:=z) (z':=z') ⟨S593.restore (build H) r,J,h⟩
omit p in
theorem isolated (H : LocalData G z) (J : LocalData G z') (h : C z=C z')
    (r : 536≤M G z) (s : 416≤M G z') :
    (M G z'=450 ∧ dot G (B z) (B z')=450 ∧ (∀ x, B z' x≤B z x)) ∨
    (M G z'=550 ∧ B z=B z' ∧ Nonempty (Relabel z z')) := by
  have u : Pair G z z' := ⟨S593.restore (build H) r,J,h⟩
  rcases Boundary603.dichotomy u s with a|a
  · exact Or.inl ⟨a,overlapOnly u a.symm,contained u s⟩
  exact Or.inr (Q602.restore451 u (by omega))

#print axioms noMass
#print axioms equalMass
#print axioms complement
#print axioms proper
#print axioms atomFive
#print axioms atomFifteen
#print axioms subOld
#print axioms subNew
#print axioms atOneCell
#print axioms atThreeCell
#print axioms fork
#print axioms at450
#print axioms twoFive
#print axioms oneWitness
#print axioms lowColumn
#print axioms regularBand
#print axioms regularRows
#print axioms singleCell
#print axioms bandBlock
#print axioms bandCap
#print axioms forcedAtom
#print axioms bandLaw
#print axioms allAtoms
#print axioms anyAtom
#print axioms capByComponents
#print axioms rigidityByComponents
#print axioms localFork
#print axioms isolated
end Q603
