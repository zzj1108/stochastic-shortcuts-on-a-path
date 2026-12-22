import Packing603
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Boundary603
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength Split601 Tensor602 Column602 Packing603
variable (p : Pair G z z')
include p
theorem missOverlap (i j : I) : missed G z z' i+overlap G z z' i j≤110 := by
  have k (x : V) : P z i x*Q z' x+P z i x*P z' j x≤P z i x := by
    unfold P Q ind;cases h : z' x <;> simp [h] <;> split <;> simp <;> split <;> decide
  have u := mono G.vs k;rw [add,(sizes p.H i).1] at u;exact u
theorem missTwo (i j : I) (m : cell G z z' i j=2) :
    80≤missed G z z' i := by
  have a := (ceilings p i j).1
  have b := forbidden p i j (by omega)
  unfold overlap at b;simp only [exc,b,m] at a;omega
theorem missMiddle (i j : I) (m : 3≤cell G z z' i j ∧ cell G z z' i j≤8) :
    80≤missed G z z' i := by
  have b := (ceilings p i j).2
  have t : 24≤cell G z z' i j*(11-cell G z z' i j) := by
    have w := Int.mul_nonneg (show 0≤cell G z z' i j-3 by omega) (show 0≤8-cell G z z' i j by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (cell G z z' i j) 11,
      Int.mul_comm (cell G z z' i j) 8] at w ⊢;omega
  omega
theorem smallProduct (i j : I) : overlap G z z' i j≤cell G z z' i j*(cell G z z' i j-1) := by
  have a := excNN p i j
  simp only [exc,overlap,Int.mul_sub,Int.mul_one] at a ⊢;omega
theorem splitAt (i j : I) (u : cell G z z' i j≤10) (n : cell G z z' i j≠0) :
    missed G z z' i≠0 := by
  intro k;have := (mismatchFree p i).mp k j;omega
theorem capSix (i j : I) (u : cell G z z' i j≤10) :
    overlap G z z' i j≤6*cell G z z' i j := by
  have a := (allCell p i j).2.1
  have b := smallProduct p i j
  by_cases e : cell G z z' i j≤7
  · have v := Int.mul_nonneg a (show 0≤7-cell G z z' i j by omega)
    simp only [Int.mul_sub,Int.mul_one,Int.mul_comm (cell G z z' i j) 7] at v b;omega
  have k := missOverlap p i j
  have t := Q602.active50 p i (splitAt p i j u (by omega))
  by_cases y : cell G z z' i j=10
  · omega
  have d := Q602.sixty p i j (by omega)
  by_cases w : cell G z z' i j=9
  · omega
  have := missMiddle p i j (by omega);omega
theorem colTotal (j : I) :
    S G.vs (P z' j)=five (fun i => overlap G z z' i j)+gain G z z' j := by
  have a := colAccount p j
  have b := colSum p j
  simp only [delta,Tensor602.cost,Tensor602.dist,col,exc,five,overlap,Int.mul_sub,
    fun (i : I) => Int.mul_comm (cell G z z' i j) 11] at a b ⊢;omega
theorem atZero (j i : I) (u : Split (col G z z' j)) (v : cell G z z' i j=0) :
    44≤delta G z' j := by
  have b := sum5 _ _ (fun k => capSix p k j (u k).2)
  have c := colSum p j
  unfold delta;rw [colTotal p,deadGain p i j v]
  simp only [five] at b c ⊢;omega
theorem atOne (j i : I) (u : ∀ k, 1≤cell G z z' k j) (v : cell G z z' i j=1) :
    28≤delta G z' j := by
  have b := dist68 (col G z z' j) (colSum p j) u
  have c := oneCap _ _ (colSum p j) (paidCol p j) i v
  have d := sum5 _ _ (fun k => excNN p k j)
  rw [colAccount p];unfold Tensor602.cost
  simp only [five] at d ⊢;omega

theorem atRegular (j : I) (u : Regular (col G z z' j)) :
    27≤delta G z' j := by
  obtain ⟨k,b,t⟩ := uniqueBig (col G z z' j) (colSum p j) u
  have a (i : I) : overlap G z z' i j≤if i=k then 3 else 0 := by
    split
    · next e => rw [e];exact atThree p _ _ b
    next e =>
      have h : cell G z z' i j=2 := t i e
      rw [forbidden p i j (by omega)]
      exact Int.le_refl _
  have d := sum5 _ _ a;rw [unit5] at d
  have c := gainBound p j;unfold delta;rw [colTotal p];omega
theorem trichotomy (j : I) (u : Split (col G z z' j)) :
    28≤delta G z' j ∨ (Regular (col G z z' j) ∧ 27≤delta G z' j) := by
  by_cases w : ∃ i, cell G z z' i j=0
  · obtain ⟨i,t⟩ := w;have := atZero p j i u t;left;omega
  have b (i : I) : 1≤cell G z z' i j := by
    have k : 0≤cell G z z' i j := (u i).1;have h : cell G z z' i j≠0 := fun e => w ⟨i,e⟩;omega
  by_cases t : ∃ i, cell G z z' i j=1
  · obtain ⟨i,g⟩ := t;exact Or.inl (atOne p j i b g)
  have k := regular (col G z z' j) (colSum p j)
    (fun i => by have := b i;have a : cell G z z' i j≠1 := fun e => t ⟨i,e⟩;unfold col;omega)
  exact Or.inr ⟨k,atRegular p j k⟩
theorem delta27 (h : ∀ i, missed G z z' i≠0) (j : I) :
    27≤delta G z' j := by
  rcases trichotomy p j (splitCol p h j) with a|⟨_,a⟩ <;> omega
theorem all415 (h : ∀ i, missed G z z' i≠0) : M G z'≤415 := by
  have b := gap5 _ 27 (delta27 p h);simp only [five,M,delta] at b ⊢;omega
theorem at415 (h : ∀ i, missed G z z' i≠0) (m : M G z'=415) (j : I) :
    delta G z' j=27 ∧ Regular (col G z z' j) := by
  have b := exact5 _ 27 (delta27 p h) (by simp only [five,M,delta] at m ⊢;omega) j
  rcases trichotomy p j (splitCol p h j) with a|⟨u,_⟩
  · omega
  exact ⟨b,u⟩


theorem at415gain (h : ∀ i, missed G z z' i≠0) (m : M G z'=415) (j : I) :
    gain G z z' j=80 ∧ five (fun i => overlap G z z' i j)=3 := by
  obtain ⟨a,u⟩ := at415 p h m j
  obtain ⟨k,b,t⟩ := uniqueBig (col G z z' j) (colSum p j) u
  have c (i : I) : overlap G z z' i j≤if i=k then 3 else 0 := by
    split
    · next e => rw [e];exact atThree p _ _ b
    next e =>
      have g : cell G z z' i j=2 := t i e
      rw [forbidden p i j (by omega)]
      exact Int.le_refl _
  have d := sum5 _ _ c;rw [unit5] at d
  have k1 := gainBound p j;unfold delta at a;rw [colTotal p] at a;omega

theorem preserved (h : 416≤M G z') : ∃ i, missed G z z' i=0 := by
  apply Classical.byContradiction;intro u
  have := all415 p (fun i e => u ⟨i,e⟩);omega
theorem contained (h : 416≤M G z') : ∀ x, B z' x≤B z x := by
  obtain ⟨i,a⟩ := preserved p h
  intro x
  rcases bBit z' x with t|t
  · have := bBit z x;omega
  obtain ⟨j,v⟩ : ∃ j, z' x=.block j := by
    rw [evalB] at t;cases e : z' x <;> simp [e] at t ⊢
  have u (y : V) : 0≤Q z y*P z' j y := by unfold Q P ind;split <;> split <;> decide
  have w := vanish G.vs _ u (allDead p i a j) x (G.all x)
  have y := congrFun (farEq p) x
  rw [show P z' j x=1 by simp [P,ind,v],Int.mul_one] at w
  have g : Q z' x=0 := by simp [Q,ind,v]
  unfold F at y;omega
theorem overlapOnly (t : 450=M G z') : dot G (B z) (B z')=450 := by
  obtain ⟨i,u⟩ := preserved p (by omega)
  exact Q602.partialOverlap p i u t
theorem nearActive (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) : active G z z'≤2 := by
  obtain ⟨i,u⟩ := h.2
  have := Q602.partialBound p i u;omega
theorem nearSupport (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) (i : I) (t : missed G z z' i≠0) :
    size (cell G z z' i)≤2 := Int.le_trans (capacity p i t) (nearActive p h)

theorem nearColumn (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) (j : I) (t : ∀ i, cell G z z' i j≠11) :
    size (col G z z' j)≤2 := by
  have w (i : I) : nz (col G z z' j i)≤nz (missed G z z' i) := by
    unfold col nz;split
    · split <;> decide
    next e =>
      have a := t i;have b := allCell p i j
      rw [if_neg (splitAt p i j (by omega) e)]
      exact Int.le_refl _
  exact Int.le_trans (sum5 _ _ w) (nearActive p h)

omit p in
theorem twoEntries (v : I → Int) (h : Split v) (s : five v=11) (k : size v≤2)
    (i : I) (n : 0<v i) : ∃ l, l≠i ∧ v l=11-v i ∧ ∀ j, j≠i → j≠l → v j=0 := by
  have u : ∃ l, l≠i ∧ v l≠0 := by
    apply Classical.byContradiction;intro t
    have a (j : I) (e : j≠i) : v j=0 := by
      by_cases b : v j=0
      · exact b
      exact False.elim (t ⟨j,e,b⟩)
    rw [single v i a] at s;have := h i;omega
  obtain ⟨l,w,y⟩ := u
  have b (j : I) : 0≤nz (v j)-(if j=i then 1 else 0)-(if j=l then 1 else 0) := by
    unfold nz;split <;> split <;> split <;> subst_vars <;> first | contradiction | omega
  have c : five (fun j => nz (v j)-(if j=i then 1 else 0)-(if j=l then 1 else 0))≤5*0 := by
    have := unit5 i 1;have := unit5 l 1;simp only [size,five] at *;omega
  have d (j : I) (e : j≠i) (g : j≠l) : v j=0 := by
    have m := exact5 _ 0 b c j
    rw [if_neg e,if_neg g] at m
    unfold nz at m;split at m <;> omega
  have a (j : I) : v j=(if j=i then v i else 0)+(if j=l then v l else 0) := by
    by_cases j1 : j=i
    · rw [j1,if_pos rfl,if_neg (Ne.symm w),Int.add_zero]
    by_cases j2 : j=l
    · rw [j2,if_pos rfl,if_neg w,Int.zero_add]
    rw [d j j1 j2,if_neg j1,if_neg j2,Int.add_zero]
  have f := congrArg five (funext a)
  have := unit5 i (v i);have := unit5 l (v l)
  simp only [five] at *;exact ⟨l,w,by omega,d⟩


theorem missUpper (i j : I) : missed G z z' i+50*cell G z z' i j≤550 := by
  have u (x : V) : P z i x*Q z' x+P z i x*A G (W z' j) x ≤ 5*P z i x := by
    by_cases a : z x=.block i
    · have b : F z' x=1 := by rw [←farEq p];unfold F;rw [evalB];simp [Q,ind,a]
      have w := (build p.J).range j x
      rw [(build p.J).rule]
      unfold F at b;rw [evalB] at b
      cases e : z' x <;> simp [P,W,C,ind,Q,a,e,FromRim.residual] at b w ⊢ <;> first | omega | split <;> omega
    simp [P,ind,a]
  have k := mono G.vs u
  rw [add,scale,(sizes p.H i).1] at k
  have b := massOnBlock p i j;unfold dot at b;unfold missed dot;omega
theorem missTen (i j : I) (u : cell G z z' i j=10) :
    missed G z z' i=50 := by
  have := missUpper p i j;have := Q602.active50 p i (splitAt p i j (by omega) (by omega));omega
theorem nearOther (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) (i j : I) (u : 0<cell G z z' i j) (v : cell G z z' i j<11) :
    ∃ l, l≠i ∧ cell G z z' l j=11-cell G z z' i j := by
  have b (k : I) : cell G z z' k j≠11 := by
    intro q
    have t := eq11 (col G z z' j) (fun r => (allCell p r j).2.1) (colSum p j) k q i (by unfold col;omega)
    rw [t,q] at v;omega
  have s : Split (col G z z' j) := by
    intro k;unfold col;have := allCell p k j;have := b k;omega
  obtain ⟨l,w,r,_⟩ := twoEntries _ s (colSum p j) (nearColumn p h j b) i u
  exact ⟨l,w,r⟩
theorem nearTenOrEighty (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) (i : I) (a : missed G z z' i≠0) :
    (∃ j, cell G z z' i j=10) ∨ 80≤missed G z z' i := by
  have t := splitRow p i a
  rcases splitOnly _ (rowSum p i) t with ⟨j,k⟩|⟨j,k⟩
  · obtain ⟨l,_,b,_⟩ := twoEntries _ t (rowSum p i) (nearSupport p h i a) j (by omega)
    exact Or.inl ⟨l,by omega⟩
  right
  by_cases w : cell G z z' i j=2
  · exact missTwo p i j w
  by_cases v : cell G z z' i j=9
  · obtain ⟨l,_,b,_⟩ := twoEntries _ t (rowSum p i) (nearSupport p h i a) j (by omega)
    exact missTwo p i l (by omega)
  exact missMiddle p i j (by omega)


theorem nearTen (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) (i : I) (a : missed G z z' i≠0) :
    ∃ j, cell G z z' i j=10 := by
  rcases nearTenOrEighty p h i a with e|e
  · exact e
  obtain ⟨j,b⟩ := maxCell (cell G z z' i)
  have k := pigeon _ (rowSum p i) j b
  have v := nearSupport p h i a;have s := splitRow p i a j
  have c := Int.mul_nonneg (show 0≤2-size (cell G z z' i) by omega) s.1
  rw [Int.sub_mul] at c
  by_cases q : cell G z z' i j=10
  · exact ⟨j,q⟩
  have y : 6≤cell G z z' i j ∧ cell G z z' i j≤9 := by omega
  obtain ⟨l,w,u⟩ := nearOther p h i j (by omega) (by omega)
  have r : 80≤missed G z z' l := by
    by_cases f : cell G z z' l j=2
    · exact missTwo p l j f
    exact missMiddle p l j (by omega)
  have d (g : I) : (if g=i then 80 else 0)+(if g=l then 80 else 0)≤missed G z z' g := by
    by_cases m : g=i
    · rw [m,if_pos rfl,if_neg (Ne.symm w)];omega
    by_cases n : g=l
    · rw [n,if_pos rfl,if_neg w];omega
    rw [if_neg m,if_neg n];exact nonnegDot G (indBit z _) (indBit z' _)
  obtain ⟨k1,k2⟩ := h.2
  have a1 := Q602.partialEq p k1 k2;have a2 := sum5 _ _ d
  have a3 := unit5 i 80;have a4 := unit5 l 80
  simp only [five] at a1 a2 a3 a4;omega
theorem nearExact (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) (i : I) :
    missed G z z' i=50*nz (missed G z z' i) := by
  unfold nz;split
  · next e => rw [e];decide
  next e =>
    obtain ⟨j,a⟩ := nearTen p h i e
    rw [missTen p i j a];decide
theorem nearAccount (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) : 550-M G z'=50*active G z z' := by
  obtain ⟨i,e⟩ := h.2
  rw [Q602.partialEq p i e,funext (nearExact p h)]
  simp only [active,size,five];omega
theorem intactDichotomy (h : 401≤M G z' ∧ ∃ i, missed G z z' i=0) : M G z'=450 ∨ M G z'=550 := by
  have v := nearAccount p h
  by_cases a : ∃ i, missed G z z' i≠0
  · obtain ⟨i,a⟩ := a
    have := Q602.activePair p i a;omega
  have b (i : I) : missed G z z' i=0 := by
    by_cases e : missed G z z' i=0
    · exact e
    exact False.elim (a ⟨i,e⟩)
  rw [Q602.partialEq p 0 (b 0),funext b] at v
  have k := Q602.partialEq p 0 (b 0);rw [funext b] at k;simp [five] at k;omega


theorem dichotomy (h : 416≤M G z') : M G z'=450 ∨ M G z'=550 :=
  intactDichotomy p ⟨by omega,preserved p h⟩
theorem dense (h : 401≤M G z') (k : M G z'≤415) (i : I) : missed G z z' i≠0 := by
  intro t;have := intactDichotomy p ⟨h,i,t⟩;omega

#print axioms missOverlap
#print axioms missTwo
#print axioms missMiddle
#print axioms smallProduct
#print axioms splitAt
#print axioms capSix
#print axioms colTotal
#print axioms atZero
#print axioms atOne
#print axioms atRegular
#print axioms trichotomy
#print axioms delta27
#print axioms all415
#print axioms at415
#print axioms at415gain
#print axioms preserved
#print axioms contained
#print axioms overlapOnly
#print axioms nearActive
#print axioms nearSupport
#print axioms nearColumn
#print axioms twoEntries
#print axioms missUpper
#print axioms missTen
#print axioms nearOther
#print axioms nearTenOrEighty
#print axioms nearTen
#print axioms nearExact
#print axioms nearAccount
#print axioms intactDichotomy
#print axioms dichotomy
#print axioms dense
end Boundary603
