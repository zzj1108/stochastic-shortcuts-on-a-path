import VariableGap
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Shortcuts.SmallExample

private theorem decreasing (i k : Nat) (hk : i+k≤1428) :
    Pell.twiceGap (1428-(i+k : Nat)) (i+k : Nat) ≤
    Pell.twiceGap (1428-(i : Int)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    have step := gap_step 1428 ((i+k : Nat) : Int)
    rw [show i+(k+1)=(i+k)+1 by omega,Int.natCast_succ]
    omega

theorem rows (ev : Bool) (j : Nat) (hj : j≤1428) :
    6*((1100*(837-j)+800*(j-837):Nat):Int) ≤
      rowScore ev 1428 837 - rowScore ev 1428 j := by
  have up (i : Nat) (lo : 837≤i) (hi : i<1428) :
      rowScore ev 1428 (i+1 : Nat) ≤ rowScore ev 1428 i-4800 := by
    have dg := decreasing 837 (i-837) (by omega)
    rw [show 837+(i-837)=i by omega] at dg
    have k : Pell.twiceGap (1428-(837:Nat)) (837:Nat)=12 := by decide
    rw [k] at dg
    have st := adjacent_rank ev 1428 i
    rw [Int.natCast_succ]
    cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at st <;> omega
  have down (i : Nat) (lo : i<837) :
      rowScore ev 1428 i ≤ rowScore ev 1428 (i+1 : Nat)-6600 := by
    have dg := decreasing i (836-i) (by omega)
    rw [show i+(836-i)=836 by omega] at dg
    have k : Pell.twiceGap (1428-(836:Nat)) (836:Nat)=4052 := by decide
    rw [k] at dg
    have st := adjacent_rank ev 1428 i
    rw [Int.natCast_succ]
    cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at st <;> omega
  have above (k : Nat) (hk : 837+k≤1428) :
      4800*(k:Int)≤rowScore ev 1428 837-rowScore ev 1428 (837+k : Nat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have z := ih (by omega);have w := up (837+k) (by omega) (by omega)
      rw [show 837+(k+1)=837+k+1 by omega];omega
  have below (k : Nat) (hk : k≤837) :
      6600*(k:Int)≤rowScore ev 1428 837-rowScore ev 1428 (837-k : Nat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have z := ih (by omega);have w := down (837-(k+1)) (by omega)
      rw [show 837-(k+1)+1=837-k by omega] at w
      omega
  by_cases h : 837≤j
  · have a := above (j-837) (by omega)
    rw [show 837+(j-837)=j by omega] at a;omega
  · have a := below (837-j) (by omega)
    rw [show 837-(837-j)=j by omega] at a;omega

variable {n : Nat}
theorem gainGap (hn : n=2*(591+837+1)) :
    chordGain (central 591 837 hn)=chordGain (shorter 591 837 hn)+6 := by
  have p := trunk_score false hn (by decide : 1≤837)
  have q := trunk_score true hn (by decide : 1≤837)
  have r : rowScore false ((591+837):Nat) 837 = rowScore true ((591+837):Nat) 837 +36 := by decide
  change 6*(chordGain (central 591 837 hn):Int)=_ at p
  change 6*(chordGain (shorter 591 837 hn):Int)=_ at q
  have v : 6*(chordGain (central 591 837 hn):Int)=6*(chordGain (shorter 591 837 hn):Int)+36 :=
    (p.trans r).trans (congrArg (fun x : Int=>x+36) q.symm)
  omega

private theorem cost (j k h D t : Nat) (hj : 1≤j) (hk : 2*j≤k)
    (off : D+1≤2*h+2*(837-j)+2*(j-837)+2)
    (hi : 837<j → D+1≤2*h+2*(j-837)+1)
    (ne : 0<h+(837-j)+(j-837)) :
    260*(D+1)+6≤1100*(837-j)+800*(j-837)+(k-1)*h*(h+t) := by
  have b : 1≤k-1 := by omega
  rw [Nat.mul_assoc (k-1) h]
  have u : h≤h*(h+t) := by
    by_cases hh : h=0
    · omega
    · exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left h (by omega))
  by_cases big : 300≤j
  · have w := Nat.mul_le_mul (by omega : 599≤k-1) u
    by_cases z : 837<j
    · have := hi z;omega
    by_cases x : j=837
    · have w' := Nat.mul_le_mul (by omega : 1600≤k-1) u
      omega
    · omega
  · have p : 520*h≤h*(h+t)+135200 := by
      by_cases a : 520≤h
      · have w := Nat.mul_le_mul_left h (show 520≤h+t by omega)
        rw [Nat.mul_comm h 520] at w;omega
      by_cases g : h≤260
      · omega
      have w := Nat.mul_le_mul_left h (show 260≤h+t by omega)
      rw [Nat.mul_comm h 260] at w;omega
    have w := Nat.mul_le_mul_right (h*(h+t)) b
    rw [Nat.one_mul] at w;omega

theorem sharp (e : Chord n) (hn : n=2*(591+837+1)) (he : e.1.val+1<e.2.val) :
    let q := central 591 837 hn
    chordGain e≤chordGain q ∧ (ordinary e 591 837 hn →
      chordGain e+260*(moveCost e q+1)+6≤chordGain q) := by
  let k := e.2.val-e.1.val
  let j := k/2
  let ev := decide (k%2=0)
  have hj : 1≤j := by dsimp [j,k];omega
  have hs : j≤1428 := by have := e.2.isLt;dsimp [j,k];omega
  have form : e.2.val=e.1.val+2*j+(if ev then 0 else 1) := by
    dsimp [ev,j,k]; split <;> simp_all <;> omega
  let h := spread (1428-j) e.1.val (if ev then 1 else 0)
  let D := moveCost e (central 591 837 hn)
  have a := shape_score e.1 e.2 ev 1428 j hn hs hj form
  have g := trunk_score ev hn (by decide : 1≤837)
  change 6*(chordGain e : Int)+_=rowScore ev 1428 (j:Int) at a
  change _=rowScore ev 1428 837 at g
  have w := rows ev j hs
  rw [←a,←g] at w
  have p : chordGain (trunk ev 591 837 hn)≤chordGain (central 591 837 hn) := by
    have eq := gainGap hn;unfold trunk;split <;> omega
  have l : chordGain e+(1100*(837-j)+800*(j-837))+(k-1)*h*(h+(if ev then 1 else 0)) ≤
      chordGain (central 591 837 hn) := by
    change 6*((1100*(837-j)+800*(j-837):Nat):Int) ≤
      6*(chordGain (trunk ev 591 837 hn):Int) -
      (6*(chordGain e:Int)+6*(((k-1)*h*(h+(if ev then 1 else 0)):Nat):Int)) at w
    omega
  refine ⟨by omega,?_⟩
  intro ord
  have ds : D+1≤2*h+2*(837-j)+2*(j-837)+2 ∧
      (837<j → D+1≤2*h+2*(j-837)+1) ∧ 0<h+(837-j)+(j-837) := by
    have v : ¬(j=837 ∧ h=0) := by
      rintro ⟨jj,hh⟩
      have eqF {a b : Fin n} (x : e.1.val=a.val) (y : e.2.val=b.val) : e=(a,b) :=
        Prod.ext (Fin.ext x) (Fin.ext y)
      dsimp only [h,spread] at hh
      have ff := form
      cases r : ev with
      | false =>
        apply ord.1;apply eqF <;> simp only [central,r,Bool.false_eq_true,↓reduceIte] at hh ff ⊢ <;> omega
      | true =>
        by_cases y : e.1.val=591
        · apply ord.2.1;apply eqF <;> simp only [shorter,r,↓reduceIte] at hh ff ⊢ <;> omega
        · apply ord.2.2;apply eqF <;> simp only [mirrorShort,r,↓reduceIte] at hh ff ⊢ <;> omega
    have ff := form
    dsimp only [D,moveCost,pathDist,central,h,spread] at v ⊢
    cases r : ev <;> simp only [r,Bool.false_eq_true,↓reduceIte] at ff v ⊢ <;> omega
  have z := cost j k h D (if ev then 1 else 0) hj (by dsimp [j];omega) ds.1 ds.2.1 ds.2.2
  change chordGain e+260*(D+1)+6≤_
  omega
#print axioms sharp
end Shortcuts.SmallExample
