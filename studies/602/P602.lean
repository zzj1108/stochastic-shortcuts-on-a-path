import Column602
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q602
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength Split601 Tensor602 Column602
variable (p : Pair G z z')
include p
theorem unitNoFee (i j : I) (t : cell G z z' i j=1) : exc G z z' i j=0 := by
  have u := excNN p i j
  have v : 0≤dot G (P z i) (P z' j) := nonnegDot G (indBit z _) (indBit z' _)
  simp only [exc] at u ⊢;rw [t] at u ⊢;omega
theorem fifty (i j : I) (t : cell G z z' i j=1) : 50≤missed G z z' i := by
  have a := (ceilings p i j).1
  rw [t,unitNoFee p i j t] at a;omega
theorem sixty (i j : I) (t : 2≤cell G z z' i j ∧ cell G z z' i j≤9) :
    60≤missed G z z' i := by
  have a := (ceilings p i j).2
  have v := interior _ t;omega
theorem active50 (i : I) (t : missed G z z' i≠0) : 50≤missed G z z' i := by
  rcases splitOnly _ (rowSum p i) (splitRow p i t) with ⟨j,h⟩|⟨j,h⟩
  · exact fifty p i j h
  have := sixty p i j h;omega
theorem fee4 (i : I) (t : missed G z z' i≠0) : 4≤charge G z z' i := by
  have a := hardSplit p i t
  have k := (Split601.bounds (cell G z z' i)).2
  have b := Int.mul_nonneg (show 0≤5-size (cell G z z' i) by omega) (feeNN p i)
  rw [Int.sub_mul] at b;omega
theorem activePair (i : I) (t : missed G z z' i≠0) : 2≤active G z z' := by
  have a := many _ (rowSum p i) (splitRow p i t)
  have b := capacity p i t;omega
theorem sum50 : 50*active G z z'≤five (missed G z z') := by
  have g (i : I) : 50*nz (missed G z z' i)≤missed G z z' i := by
    unfold nz;split
    · next e => rw [e];decide
    · next e => rw [Int.mul_one];exact active50 p i e
  have k := sum5 _ _ g;simp only [active,size,five] at k ⊢;omega
theorem partialEq (i : I) (t : missed G z z' i=0) :
    550-M G z'=five (missed G z z') := by
  rw [rowAccount p,funext (allDead p i t)]
  simp [five]
theorem partialBound (i : I) (t : missed G z z' i=0) :
    50*active G z z'≤550-M G z' := by
  rw [partialEq p i t];exact sum50 p
theorem fullRaw (h : ∀ i, missed G z z' i≠0) : 20≤five (charge G z z') :=
  gap5 _ 4 (fun i => fee4 p i (h i))
theorem fullCost (h : ∀ i, missed G z z' i≠0) : 80≤five (Tensor602.cost G z z') :=
  gap5 _ 16 (eachCost p h)
theorem fullBound (h : ∀ i, missed G z z' i≠0) : M G z'≤450 := by
  have := fullRaw p h;have := fullCost p h;have := globalAccount p;omega
theorem gap100 (i : I) (t : missed G z z' i≠0) : M G z'≤450 := by
  by_cases g : ∃ l, missed G z z' l=0
  · obtain ⟨l,u⟩ := g;have := partialBound p l u;have := activePair p i t;omega
  exact fullBound p (fun l e => g ⟨l,e⟩)
theorem noSplit (h : 451≤M G z') (i : I) : missed G z z' i=0 := by
  by_cases t : missed G z z' i=0
  · exact t
  have := gap100 p i t;omega
theorem restore451 (h : 451≤M G z') :
    M G z'=550 ∧ B z=B z' ∧ Nonempty (Relabel z z') := by
  have k := noSplit p h
  have g := partialEq p 0 (k 0)
  rw [funext k] at g;simp [five] at g
  have b := from531 p (by omega)
  exact ⟨b.2.1,b.1,b.2.2⟩
theorem unique451 (h : 451≤M G z') :
    ∃ r : Relabel z z', ∀ s : Relabel z z', r.forward=s.forward ∧ r.back=s.back := by
  obtain ⟨m,_,⟨r⟩⟩ := restore451 p h
  exact ⟨r,fun s => mapsUnique p.H (S593.restore (build p.J) (by omega)) r s⟩

omit p in
theorem asymmetric (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : 536≤M G z) (j : 451≤M G z') :
    M G z=550 ∧ M G z'=550 ∧ B z=B z' ∧ Nonempty (Relabel z z') :=
  ⟨(S593.from536 H h).1,restore451 (G:=G) (z:=z) (z':=z') ⟨S593.restore (build H) h,J,e⟩ j⟩

theorem fullExact (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') :
    (∀ i, charge G z z' i=4) ∧ (∀ j, Tensor602.cost G z z' j=16) := by
  have := globalAccount p;have := fullCost p h;have := fullRaw p h
  exact ⟨exact5 _ 4 (fun i => fee4 p i (h i)) (by omega),
         exact5 _ 16 (eachCost p h) (by omega)⟩
theorem fullProfile (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (j : I) :
    Regular (col G z z' j) ∧ gain G z z' j=80 := by
  have a := (fullExact p h t).2 j;unfold Tensor602.cost at a
  rcases columnGap (col G z z' j) (gain G z z' j) (colSum p j) (splitCol p h j) (paidCol p j) with b|⟨u,k,y⟩
  · omega
  exact ⟨u,by omega⟩
theorem partialExact (i : I) (t : missed G z z' i=0) (r : 450=M G z') :
    active G z z'=2 := by
  have a := partialBound p i t
  have b := partialEq p i t
  have k : ∃ j, missed G z z' j≠0 := by
    apply Classical.byContradiction;intro u
    have e (j : I) : missed G z z' j=0 := by
      by_cases f : missed G z z' j=0
      · exact f
      exact False.elim (u ⟨j,f⟩)
    rw [funext e] at b;simp [five] at b;omega
  obtain ⟨j,u⟩ := k;have := activePair p j u;omega


theorem fullRows (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (i : I) :
    Regular (cell G z z' i) := fun j => (fullProfile p h t j).1 i
theorem fullMissed (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (i : I) :
    missed G z z' i=100 := by
  have u : spread G z z' i=96 := dist96 _ (rowSum p i) (fullRows p h t i)
  rw [splitRows p,u,(fullExact p h t).1 i];decide
theorem oneLarge (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (i : I) :
    ∃ j, cell G z z' i j=3 ∧ ∀ l, l≠j → cell G z z' i l=2 :=
  uniqueBig _ (rowSum p i) (fullRows p h t i)
theorem atLarge (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (i j : I) (a : cell G z z' i j=3) :
    exc G z z' i j=4 := by
  have k := (ceilings p i j).1
  rw [a,fullMissed p h t i] at k
  have u := excLe p i j;rw [(fullExact p h t).1 i] at u;omega
theorem atSmall (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (i j : I) (a : cell G z z' i j=2) :
    exc G z z' i j=0 := by
  obtain ⟨l,b,_⟩ := oneLarge p h t i
  have c (k : I) : (if k=l then (4:Int) else 0)≤exc G z z' i k := by
    split
    · next e => rw [e,atLarge p h t i l b];exact Int.le_refl _
    · exact excNN p i k
  have q (k : I) : 0≤exc G z z' i k-(if k=l then (4:Int) else 0) := by have := c k;omega
  have w : five (fun k => exc G z z' i k-(if k=l then (4:Int) else 0))≤5*0 := by
    have f := (fullExact p h t).1 i;have g := unit5 l 4
    simp only [charge,five] at f g ⊢;omega
  have v := exact5 _ 0 q w j
  rw [if_neg (show j≠l by intro e;rw [e] at a;omega)] at v;omega
theorem overlapTwo (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (i j : I) :
    dot G (P z i) (P z' j)=2 := by
  rcases fullRows p h t i j with e|e
  · have k := atSmall p h t i j e;simp only [exc,e] at k;omega
  have k := atLarge p h t i j e;simp only [exc,e] at k;omega
theorem newNinety (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') (j : I) :
    S G.vs (P z' j)=90 := by
  have q := colAccount p j
  have l := (fullExact p h t).2 j
  have k := colSum p j
  have d := dist96 _ (colSum p j) (fullProfile p h t j).1
  rw [l] at q
  simp only [delta,Tensor602.dist,col,five,exc,overlapTwo p h t,Int.mul_sub,
    fun (i : I) => Int.mul_comm (cell G z z' i j) 11] at q k d
  omega


theorem partialMissed (i : I) (t : missed G z z' i=0) (r : 450=M G z') (l : I)
    (a : missed G z z' l≠0) : missed G z z' l=50 := by
  have b := partialExact p i t r
  have c := partialEq p i t
  have u (j : I) : 0≤missed G z z' j-50*nz (missed G z z' j) := by
    unfold nz;split
    · next e => rw [e];decide
    · next e => have := active50 p j e;omega
  have k : five (fun j => missed G z z' j-50*nz (missed G z z' j))≤5*0 := by
    simp only [active,size,five] at b c ⊢;omega
  have w := exact5 _ 0 u k l;rw [show nz (missed G z z' l)=1 from if_neg a] at w;omega
theorem partialProfile (i : I) (t : missed G z z' i=0) (r : 450=M G z') (l : I)
    (a : missed G z z' l≠0) (j : I) :
    cell G z z' l j=0 ∨ cell G z z' l j=1 ∨ cell G z z' l j=10 := by
  have u := partialMissed p i t r l a
  have b := splitRow p l a j
  have k : ¬(2≤cell G z z' l j ∧ cell G z z' l j≤9) := fun h => by have := sixty p l j h;omega
  omega
theorem partialSupport (i : I) (t : missed G z z' i=0) (r : 450=M G z') (l : I)
    (a : missed G z z' l≠0) : size (cell G z z' l)=2 := by
  have k := many _ (rowSum p l) (splitRow p l a)
  have d := capacity p l a;have := partialExact p i t r;omega
theorem partialLarge (i : I) (t : missed G z z' i=0) (r : 450=M G z') (l : I)
    (a : missed G z z' l≠0) : ∃ j, cell G z z' l j=10 := by
  obtain ⟨j,w⟩ := maxCell (cell G z z' l)
  have k := pigeon _ (rowSum p l) j w
  rw [partialSupport p i t r l a] at k
  have := partialProfile p i t r l a j
  exact ⟨j,by omega⟩
theorem partialUnit (i : I) (t : missed G z z' i=0) (r : 450=M G z') (l : I)
    (a : missed G z z' l≠0) : ∃ j, cell G z z' l j=1 := by
  rcases splitOnly _ (rowSum p l) (splitRow p l a) with u|⟨j,b⟩
  · exact u
  have := partialProfile p i t r l a j;omega
theorem fullOverlap (h : ∀ i, missed G z z' i≠0) (t : 450=M G z') :
    dot G (B z) (B z')=50 := by
  have k : dot G (B z) (B z')=five (fun i => five (fun j => dot G (P z i) (P z' j))) := by
    simp only [dot,B,five,Int.add_mul,Int.mul_add,add];omega
  rw [k];simp only [five,overlapTwo p h t];decide
theorem partialOverlap (i : I) (t : missed G z z' i=0) (r : 450=M G z') :
    dot G (B z) (B z')=450 := by
  have f (x : V) : B z' x=B z x*B z' x+Q z x*B z' x := by
    rw [←Int.add_mul,←show F z x=B z x+Q z x from rfl,farEq p]
    unfold F;rw [evalB];cases e : z' x <;> simp [Q,ind,e]
  have k := congrArg (S G.vs) (funext f)
  have q : S G.vs (B z')=450 := by rw [r];unfold B M;simp only [five,add]
  have b : dot G (Q z) (B z')=0 := by
    have w : dot G (Q z) (B z')=five (gain G z z') := by simp only [B,gain,five,dot,Int.mul_add,add]
    rw [w,funext (allDead p i t)];decide
  rw [add,q] at k;unfold dot at b ⊢;omega
theorem overlapAlternative (r : 450=M G z') : dot G (B z) (B z')=50 ∨ dot G (B z) (B z')=450 := by
  by_cases a : ∃ i, missed G z z' i=0
  · obtain ⟨i,t⟩ := a;exact Or.inr (partialOverlap p i t r)
  exact Or.inl (fullOverlap p (fun i h => a ⟨i,h⟩) r)


theorem fullNear (h : ∀ i, missed G z z' i≠0) (t : 447≤M G z') (j : I) :
    Regular (col G z z' j) ∧ 77≤gain G z z' j ∧ gain G z z' j≤80 := by
  have k : Tensor602.cost G z z' j<20 := by
    apply Classical.byContradiction;intro a
    have u (i : I) : 16+(if i=j then 4 else 0)≤Tensor602.cost G z z' i := by
      split
      · next e => rw [e];omega
      · have := eachCost p h i;omega
    have b := sum5 _ _ u;have w := unit5 j 4
    have := fullRaw p h;have := globalAccount p
    simp only [five] at *;omega
  exact lowCost _ _ (colSum p j) (splitCol p h j) (paidCol p j) k
theorem noUnitPartial (i : I) (u : missed G z z' i=0) (l : I) (t : missed G z z' l≠0)
    (a : ∀ j, cell G z z' l j≠1) : M G z'≤440 := by
  rcases splitOnly _ (rowSum p l) (splitRow p l t) with ⟨j,b⟩|⟨j,b⟩
  · exact False.elim (a j b)
  have k := sixty p l j b
  have d (r : I) : 50*nz (missed G z z' r)+(if r=l then 10 else 0)≤missed G z z' r := by
    by_cases w : r=l
    · rw [w,if_pos rfl,show nz (missed G z z' l)=1 from if_neg t];omega
    rw [if_neg w];unfold nz;split
    · next e => rw [e];decide
    · next e => have := active50 p r e;omega
  have f := sum5 _ _ d
  have g := unit5 l 10
  have y := activePair p l t
  have z1 := partialEq p i u
  simp only [active,size,five] at y z1 f g;omega

#print axioms unitNoFee
#print axioms fifty
#print axioms sixty
#print axioms active50
#print axioms fee4
#print axioms activePair
#print axioms sum50
#print axioms partialEq
#print axioms partialBound
#print axioms fullRaw
#print axioms fullCost
#print axioms fullBound
#print axioms gap100
#print axioms noSplit
#print axioms restore451
#print axioms unique451
#print axioms asymmetric
#print axioms fullExact
#print axioms fullProfile
#print axioms partialExact
#print axioms fullRows
#print axioms fullMissed
#print axioms oneLarge
#print axioms atLarge
#print axioms atSmall
#print axioms overlapTwo
#print axioms newNinety
#print axioms partialMissed
#print axioms partialProfile
#print axioms partialSupport
#print axioms partialLarge
#print axioms partialUnit
#print axioms fullOverlap
#print axioms partialOverlap
#print axioms overlapAlternative
#print axioms fullNear
#print axioms noUnitPartial
end Q602
