import Mixed601
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Split601
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength

def nz (x : Int) := if x=0 then (0:Int) else 1
def size (v : I → Int) := five (fun j => nz (v j))
def active (G : Graph V) (z z' : V → Zone) := size (missed G z z')

theorem bounds (v : I → Int) : 0≤size v ∧ size v≤5 := by
  have k (j : I) : 0≤nz (v j) ∧ nz (v j)≤1 := by unfold nz;split <;> decide
  have a := k 0;have a := k 1;have a := k 2;have a := k 3;have a := k 4
  simp only [size,five];omega
theorem nzBound (v : I → Int) (j : I) (p : v j≠0) : 1≤size v := by
  have k (x : I) : 0≤nz (v x) := by unfold nz;split <;> decide
  have a := k 0;have a := k 1;have a := k 2;have a := k 3;have a := k 4
  have u : nz (v j)=1 := if_neg p
  simp only [size,five];rcases cases5 j with h|h|h|h|h <;> subst j <;> omega
theorem maxCell (v : I → Int) : ∃ j, ∀ k, v k≤v j := by
  have t : ∃ j : I, v 0≤v j ∧ v 1≤v j ∧ v 2≤v j ∧ v 3≤v j ∧ v 4≤v j := by
    apply Classical.byContradiction;intro h
    have m (j : I) : ¬(v 0≤v j ∧ v 1≤v j ∧ v 2≤v j ∧ v 3≤v j ∧ v 4≤v j) := fun p => h ⟨j,p⟩
    have a := m 0;have a := m 1;have a := m 2;have a := m 3;have a := m 4
    omega
  obtain ⟨j,q⟩ := t
  exact ⟨j,fun k => by rcases cases5 k with h|h|h|h|h <;> subst k <;> omega⟩
theorem eq11 (v : I → Int) (p : ∀ i, 0≤v i) (s : five v=11)
    (j : I) (q : v j=11) (i : I) (t : v i≠0) : i=j := by
  have b := p 0;have b := p 1;have b := p 2;have b := p 3;have b := p 4
  unfold five at s
  rcases cases5 j with h|h|h|h|h <;> rcases cases5 i with f|f|f|f|f <;> subst i <;> subst j <;> first | rfl | omega

theorem sumSwap (l : I → I → Int) :
    five (fun j => five (fun i => l i j))=five (fun i => five (l i)) := by
  simp only [five];omega
theorem pigeon (v : I → Int) (s : five v=11) (j : I) (m : ∀ k, v k≤v j) :
    11≤size v*v j := by
  have k (x : I) : v x≤nz (v x)*v j := by
    unfold nz;split
    · next e => rw [e,Int.zero_mul];omega
    · rw [Int.one_mul];exact m x
  have t := sum5 _ _ k
  simp only [size,five,Int.add_mul] at s t ⊢;omega
theorem dispersion (v : I → Int) (s : five v=11) (j : I) :
    let l := five (fun x => v x*(11-v x))
    l≤66+6*size v ∧ l≤110-v j*(v j-1) := by
  have k (x : I) : v x*(11-v x)≤6*v x+6*nz (v x) := by
    unfold nz;split
    · next e => rw [e];decide
    · have u := gap (v x-2)
      simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_comm (v x) 2,Int.mul_comm (v x) 11] at u ⊢;omega
  have t := sum5 _ _ k
  have a (x : I) : v x*(11-v x) ≤10*v x-(if x=j then v j*(v j-1) else 0) := by
    have q := gap (v x)
    by_cases h : x=j
    · rw [h,if_pos rfl];simp only [Int.mul_sub,Int.mul_one,Int.mul_comm (v j) 11];omega
    rw [if_neg h];simp only [Int.mul_sub,Int.mul_one,Int.mul_comm (v x) 11] at q ⊢;omega
  have l := sum5 _ _ a
  have u := unit5 j (v j*(v j-1))
  simp only [size,five] at l t u s ⊢;omega

theorem numerics (m n d e : Int) (h : 0≤m ∧ m≤10) (b : 0≤n ∧ n≤5)
    (w : 11≤n*m) (k : e≤66+6*n) (r : e≤110-m*(m-1))
    (c : 5*(m*(11-m))≤e+6*d) (l : 10*(m*(11-m))≤3*(e+d)) :
    20≤n*d := by
  have a : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  have t : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases a with u|u|u|u|u|u|u|u|u|u|u <;> subst m <;>
    rcases t with v|v|v|v|v|v <;> subst n <;> omega

variable (p : Pair G z z')
include p
theorem hardSplit (i : I) (y : missed G z z' i≠0) :
    20 ≤ size (cell G z z' i)*charge G z z' i := by
  obtain ⟨j,m⟩ := maxCell (cell G z z' i)
  have q := rowSum p i
  have t := allCell p i j
  have a : cell G z z' i j≠11 := by
    intro h;apply y;rw [mismatchFree p i]
    intro k
    by_cases u : cell G z z' i k=0
    · exact Or.inl u
    have f := eq11 _ (fun x => (allCell p i x).2.1) q j h k u
    rw [f];exact Or.inr h
  have h := dispersion _ q j
  have b := ceilings p i j
  have u := excLe p i j
  have l := splitRows p i
  let e := spread G z z' i
  apply numerics (cell G z z' i j) _ _ e ⟨t.2.1,by omega⟩ (bounds _) (pigeon _ q j m) h.1 h.2
  · dsimp only at b;unfold e;omega
  · dsimp only at b;unfold e;omega


theorem feeNN (i : I) : 0≤charge G z z' i := by
  have t := sum5 (fun _ => 0) _ (excNN p i)
  unfold charge;simpa [five] using t
theorem capacity (i : I) (h : missed G z z' i≠0) :
    size (cell G z z' i)≤active G z z' := by
  let t := fun k j => nz (missed G z z' k)*cell G z z' k j
  have u (j : I) : 11*nz (cell G z z' i j) ≤ five (fun k => t k j) := by
    have w (k : I) : 0≤t k j := by
      have b := (allCell p k j).2.1
      unfold t nz;split <;> omega
    by_cases s : cell G z z' i j=0
    · have b := sum5 (fun _ => 0) _ w
      simpa [five,nz,s] using b
    have a (k : I) : t k j=cell G z z' k j := by
      unfold t nz;split
      · next e =>
        rcases (mismatchFree p k).mp e j with l|l
        · rw [l];decide
        · have g := eq11 (fun x => cell G z z' x j) (fun x => (allCell p x j).2.1)
            (colSum p j) k l i s
          rw [←g] at e;omega
      · rw [Int.one_mul]
    rw [funext a,colSum p j];simp [nz,s]
  have b := sum5 _ _ u
  rw [sumSwap t] at b
  have m (k : I) : five (t k)=11*nz (missed G z z' k) := by
    have q := rowSum p k
    simp only [t,five,← Int.mul_add] at q ⊢
    rw [q,Int.mul_comm]
  simp only [m] at b
  simp only [five,size,active] at b ⊢;omega

theorem allFees : 20*active G z z' ≤ active G z z'*five (charge G z z') := by
  have a (i : I) : 20*nz (missed G z z' i)≤active G z z'*charge G z z' i := by
    have g := feeNN p i
    by_cases h : missed G z z' i=0
    · have b : 0≤active G z z' := (bounds _).1
      simpa [nz,h] using Int.mul_nonneg b g
    have t := hardSplit p i h
    have u := Int.mul_nonneg (show 0≤active G z z'-size (cell G z z' i) by have := capacity p i h;omega) g
    rw [Int.sub_mul] at u
    rw [show nz (missed G z z' i)=1 from if_neg h];omega
  have v := sum5 _ _ a
  simp only [five,active,size,Int.mul_add] at v ⊢
  exact v
theorem gap20 (i : I) (h : missed G z z' i≠0) : M G z' ≤530 := by
  have a := allFees p
  have t : 1≤active G z z' := nzBound _ i h
  have q := totalBudget p
  apply Classical.byContradiction;intro g
  have b := Int.mul_pos (show 0<active G z z' by omega) (show 0<20-five (charge G z z') by omega)
  rw [Int.mul_sub,Int.mul_comm (active G z z') 20] at b;omega
theorem from531 (k : 531≤M G z') : B z=B z' ∧ M G z'=550 ∧ Nonempty (Relabel z z') := by
  have w (i : I) : missed G z z' i=0 := by
    by_cases a : missed G z z' i=0
    · exact a
    have := gap20 p i a;omega
  have b (x : V) : B z x≤B z' x := by
    rcases bBit z x with e|e
    · have := bBit z' x;omega
    obtain ⟨i,h⟩ : ∃ i, z x=.block i := by
      rw [evalB] at e;cases a : z x <;> simp [a] at e ⊢
    have t (y : V) : 0≤P z i y*Q z' y := by
      unfold P Q ind;split <;> split <;> decide
    have v := vanish G.vs _ t (w i) x (G.all x)
    have u := congrFun (farEq p) x
    have a : P z i x=1 := if_pos h
    have c : Q z x=0 := by simp [Q,ind,h]
    rw [a,Int.one_mul] at v;unfold F at u;omega
  have m := mono G.vs b
  rw [S595.sumB p.H] at m
  have g : S G.vs (B z')=M G z' := by unfold B M;simp only [five,add]
  rw [g] at m
  have j := S593.restore (build p.J) (by omega)
  exact ⟨identical p.H j (sameRim p),(S593.from536 p.J (by omega)).1,bijective p.H j (sameRim p)⟩
omit p in
theorem asymmetric (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : 536≤M G z) (j : 531≤M G z') :
    M G z=550 ∧ M G z'=550 ∧ B z=B z' ∧ Nonempty (Relabel z z') := by
  have k := from531 (G:=G) (z:=z) (z':=z') ⟨S593.restore (build H) h,J,e⟩ j
  exact ⟨(S593.from536 H h).1,k.2.1,k.1,k.2.2⟩


omit p in
theorem combined (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : 1081≤M G z+M G z') :
    M G z=550 ∧ M G z'=550 ∧ B z=B z' ∧ Nonempty (Relabel z z') := by
  have a := S593.dichotomy H
  have b := S593.dichotomy J
  by_cases u : 536≤M G z
  · exact asymmetric H J e u (by omega)
  obtain ⟨y,x,_,_⟩ := asymmetric J H e.symm (by omega) (by omega)
  omega

#print axioms bounds
#print axioms nzBound
#print axioms maxCell
#print axioms eq11
#print axioms sumSwap
#print axioms pigeon
#print axioms dispersion
#print axioms numerics
#print axioms hardSplit
#print axioms feeNN
#print axioms capacity
#print axioms allFees
#print axioms gap20
#print axioms from531
#print axioms asymmetric
#print axioms combined
end Split601
