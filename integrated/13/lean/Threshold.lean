import FromRim
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Strength
open Paths Study563 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}

theorem unit5 (i : I) (r : Int) : five (fun a => if a=i then r else 0)=r := by
  rcases FromRim.cases5 i with h|h|h|h|h <;> subst i <;> simp [five]

theorem sum5 (g h : I → Int) (k : ∀ x, g x≤h x) : five g ≤ five h := by
  have := k 0; have := k 1; have := k 2; have := k 3; have := k 4
  unfold five; omega

theorem low (v : I → Int) (p : ∀ i, 0≤v i)
    (q : ∀ i j, i≠j → v i+v j=0 ∨ 3≤v i+v j) (h : five v≤8) :
    ∃ i, v i=0 := by
  by_cases e : ∃ i, v i=0
  · exact e
  have a (i : I) : 0<v i := by
    have k : v i≠0 := fun u=>e ⟨i,u⟩
    have := p i; omega
  have b (i : I) : 2≤v i := by
    by_cases y : v i=1
    · have m (j : I) : (2-(if j=i then 1 else 0):Int) ≤ v j := by
        split
        · next x => rw [x,y];decide
        · next x => have := q j i x; have := a j; omega
      have t := sum5 _ _ m
      have u := unit5 i 1
      simp only [five] at t u h; omega
    · have := a i;omega
  have := sum5 (fun _ => 2) v b
  simp only [five] at this h; omega

theorem deleteTwo (v : I → Int) (j k : I) (t : Int) (ne : j≠k)
    (h : ∀ x, x≠j → x≠k → v x=t) : five v = v j + v k + 3*t := by
  have b (x : I) : v x=t+(if x=j then v j-t else 0)+(if x=k then v k-t else 0) := by
    by_cases e : x=j
    · rw [e,if_pos rfl,if_neg ne];omega
    by_cases a : x=k
    · rw [a,if_neg (Ne.symm ne),if_pos rfl];omega
    rw [h x e a,if_neg e,if_neg a];omega
  have r := unit5 j (v j-t)
  have s := unit5 k (v k-t)
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4
  simp only [five] at r s ⊢;omega

theorem few (v : I → Int) (s : ∀ x, v x=0 ∨ 3≤v x) (w : five v≤8)
    (j k : I) (ne : j≠k) (a : 0<v j) (b : 0<v k) :
    ∀ x, x≠j → x≠k → v x=0 := by
  intro x l r
  by_cases u : v x=0
  · exact u
  have low3 (y : I) : (if y=j then 3 else 0)+(if y=k then 3 else 0)+
      (if y=x then 3 else 0) ≤ v y := by
    by_cases t : y=x
    · rw [t,if_neg l,if_neg r,if_pos rfl];have := s x;omega
    rw [if_neg t]
    by_cases f : y=j
    · rw [f,if_pos rfl,if_neg ne];have := s j;omega
    rw [if_neg f]
    by_cases g : y=k
    · rw [g,if_pos rfl];have := s k;omega
    rw [if_neg g];have := s y;omega
  have m := sum5 _ _ low3
  have uj := unit5 j 3;have uk := unit5 k 3;have ux := unit5 x 3
  simp only [five] at m uj uk ux w; omega

theorem rowBound (a b t q : Int) (ha : 0≤a ∧ a≤4) (_hb : 0≤b ∧ b≤4)
    (ht : 0≤t ∧ t≤1) (hq : q=0 ∨ q=1) (w : a+b+3*t=5*q) :
    2*(if a-t=0 then 0 else 1) + 11*(q-t) ≤ (a-t)*(a-t)+(b-t)*(b-t) := by
  have r : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have m : t=0 ∨ t=1 := by omega
  have n : b=5*q-3*t-a := by omega
  rw [n]
  rcases r with x|x|x|x|x <;> rcases m with y|y <;> rcases hq with z|z <;>
    subst a <;> subst t <;> subst q <;> first | decide | omega

theorem exclude (H : Loose G z f) (i j k : I) (q : delta G z i=0)
    (u : 0<delta G z j) (v : 0<delta G z k) (ne : j≠k)
    (free : ∀ x, x≠j → x≠k → delta G z x=0) (h : five (delta G z)≤8) : False := by
  have b (x : V) : f j x + f k x + 3*f i x = 5*Q z x := by
    have e := deleteTwo (fun l=>f l x) j k (f i x) ne
      (fun l y w => agree H l i (free l y w) q x)
    exact e.symm.trans (H.row x)
  have t := deleteTwo (delta G z) j k 0 ne free
  have e : j≠i := by intro w;rw [w] at u;omega
  have g : k≠i := by intro w;rw [w] at v;omega
  have d := dist H j i e
  have a := dist H k i g
  have p : 58≤S G.vs (supp (diff f j i)) := by
    by_cases y : ∀ x, diff f j i x=0
    · unfold dot at d
      simp only [y,Int.zero_mul,fixed,Int.mul_zero] at d;omega
    obtain ⟨x,r⟩ := Classical.not_forall.mp y
    exact (support G _ x r (modular H j i x).2 (fun y => (modular H j i y).1)).1
  have m (x : V) : 2*supp (diff f j i) x+11*(Q z x-f i x) ≤
      diff f j i x * diff f j i x + diff f k i x * diff f k i x :=
    rowBound _ _ _ _ (H.range j x) (H.range k x) ⟨(H.range i x).1,full H i q x⟩
      (by unfold Q ind;split <;> simp) (b x)
  have c := mono G.vs m
  simp only [add,scale,sub] at c
  have eq : S G.vs (fun x => f j x+f k x+3*f i x) = S G.vs (fun x => 5*Q z x) :=
    congrArg (S G.vs) (funext b)
  simp only [add,scale] at eq
  have ci := (moments H i).1
  have cj := (moments H j).1
  have ck := (moments H k).1
  unfold dot at d a
  omega

theorem improved (H : Loose G z f) (h : 542≤M G z) : Painted G z := by
  have w : five (delta G z)≤8 := by simp only [delta,M,five] at *;omega
  obtain ⟨i,q⟩ := low _ (nonneg H) (gapPair H) w
  have s (j : I) : delta G z j=0 ∨ 3≤delta G z j := by
    by_cases e : j=i
    · exact Or.inl (e.symm ▸ q)
    have := gapPair H j i e;omega
  by_cases p : ∀ j, delta G z j=0
  · exact fourOfFive H i (fun j _ => p j)
  obtain ⟨j,u⟩ := Classical.not_forall.mp p
  have hj : 0<delta G z j := by have := s j;omega
  apply fourOfFive H j
  intro k g
  by_cases y : delta G z k=0
  · exact y
  have hk : 0<delta G z k := by have := s k;omega
  exact False.elim (exclude H i j k q hj hk (Ne.symm g)
    (few _ s w j k (Ne.symm g) hj hk) w)

theorem from542 (H : FromRim.LocalData G z) (h : 542≤M G z) :
    M G z=550 ∧ S G.vs (Q z)=2420 ∧ (∀ i x, FromRim.residual G z i x=Q z x) ∧
    ∀ i j, S G.vs (P z i)=110 ∧ E G z i=E G z j ∧ E G z i≤28 ∧ E G z i%2=0 := by
  have T := improved (FromRim.build H) h
  have r (i : I) := (sizes T i).1
  exact FromRim.from_rim H (by simp only [M,five,r];decide)

#print axioms rowBound
#print axioms exclude
#print axioms improved
#print axioms from542
end Strength
