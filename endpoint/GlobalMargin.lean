import EdgeShape
set_option autoImplicit false
namespace Shortcuts
def trunk (ev : Bool) {n : Nat} (l m : Nat) (hn : n=2*(l+m+1)) :=
  if ev then shorter l m hn else central l m hn

theorem trunk_score (ev : Bool) {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 1≤m) :
    6*(chordGain (trunk ev l m hn) : Int)=rowScore ev (l+m : Nat) m := by
  cases ev with
  | false =>
    let e := central l m hn
    have h := shape_score e.1 e.2 false (l+m) m (by omega) (by omega) hm (by rfl)
    have zero : spread (l+m-m) e.1.val 0=0 := by simp [e,central,spread]
    simpa only [Bool.false_eq_true,↓reduceIte,zero,Nat.mul_zero,Nat.zero_add,Int.natCast_zero,
      Int.mul_zero,Int.add_zero,trunk,chordGain,e] using h
  | true =>
    let e := shorter l m hn
    have h := shape_score e.1 e.2 true (l+m) m (by omega) (by omega) hm (by change l+2*m=l+2*m+0;omega)
    have zero : spread (l+m-m) e.1.val 1=0 := by dsimp [e,shorter,spread];omega
    simpa only [↓reduceIte,zero,Nat.mul_zero,Nat.zero_add,Nat.zero_mul,Int.natCast_zero,
      Int.mul_zero,Int.add_zero,trunk,chordGain,e] using h

def ordinary {n : Nat} (e : Chord n) (l m : Nat) (hn : n=2*(l+m+1)) :=
  e≠central l m hn ∧ e≠shorter l m hn ∧ e≠mirrorShort l m hn

theorem loss_components {n l m j : Nat} (e : Chord n) (ev : Bool)
    (hn : n=2*(l+m+1)) (hm : 3≤m) (hj : 1≤j) (hs : j≤l+m)
    (hk : e.2.val=e.1.val+2*j+(if ev then 0 else 1))
    (dg : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2) :
    let w := min l m-2
    let h := spread (l+m-j) e.1.val (if ev then 1 else 0)
    let k := e.2.val-e.1.val
    chordGain e + w*((m-j)+(j-m)) + (k-1)*h*(h+(if ev then 1 else 0))
      ≤ chordGain (trunk ev l m hn) := by
  have cross := span_separation ev l m j hm hs dg
  have act := shape_score e.1 e.2 ev (l+m) j (by omega) hs hj hk
  have top := trunk_score ev hn (by omega : 1≤m)
  dsimp only at *
  change 6*((chordGain e : Nat) : Int)+_=_ at act
  simp only [Int.natCast_mul,Int.natCast_add] at cross act top ⊢
  rw [←act,←top] at cross
  rw [Int.mul_assoc] at cross
  -- Put the natural products occurring in the goal under a single cast.
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul]
  omega

private theorem endpoints {n : Nat} (e : Chord n) (l m j : Nat) (ev : Bool)
    (hn : n=2*(l+m+1)) (hj : j≤l+m)
    (hk : e.2.val=e.1.val+2*j+(if ev then 0 else 1)) :
    let h := spread (l+m-j) e.1.val (if ev then 1 else 0)
    let δ := (m-j)+(j-m)
    let D := moveCost e (central l m hn)
    D+1 ≤ 2*h+4*δ+4 ∧
    (h+δ=0 → e=central l m hn ∨ e=shorter l m hn ∨ e=mirrorShort l m hn) := by
  dsimp only
  constructor
  · unfold moveCost pathDist spread
    simp only [central]; cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  · intro hzero
    have eqF {a b : Fin n} (x : e.1.val=a.val) (y : e.2.val=b.val) : e=(a,b) :=
      Prod.ext (Fin.ext x) (Fin.ext y)
    unfold spread at hzero
    cases ev with
    | false =>
      left; apply eqF <;> simp only [central,Bool.false_eq_true,↓reduceIte] at * <;> omega
    | true =>
      simp only [↓reduceIte] at *
      by_cases eq : e.1.val=l
      · right; left; apply eqF <;> simp only [shorter] <;> omega
      · right; right; apply eqF <;> simp only [mirrorShort] <;> omega

theorem edge_margin {n l m : Nat} (e : Chord n) (hn : n=2*(l+m+1))
    (hm : 3≤m) (hc : n≤16*(min l m-2)) (hk : e.1.val+1<e.2.val)
    (dg : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2)
    (top : chordGain (shorter l m hn)≤chordGain (central l m hn)) :
    let M := chordGain (central l m hn)
    let loss := M-chordGain e
    chordGain e≤M ∧ (ordinary e l m hn →
      (min l m-2)≤loss ∧ n*(moveCost e (central l m hn)+1)≤1280*loss) := by
  let w := min l m-2
  let k := e.2.val-e.1.val
  let j := k/2
  let ev := decide (k%2=0)
  have hj : 1≤j := by dsimp [j,k];omega
  have hs : j≤l+m := by have := e.2.isLt;dsimp [j,k];omega
  have form : e.2.val=e.1.val+2*j+(if ev then 0 else 1) := by
    dsimp [ev,j,k]; split <;> simp_all <;> omega
  let h := spread (l+m-j) e.1.val (if ev then 1 else 0)
  let δ := (m-j)+(j-m)
  let M := chordGain (central l m hn)
  let loss := M-chordGain e
  let D := moveCost e (central l m hn)
  have sc := loss_components e ev hn hm hj hs form dg
  have high : chordGain (trunk ev l m hn)≤M := by cases ev <;> simp_all [trunk,M]
  change chordGain e+w*δ+(k-1)*h*(h+(if ev then 1 else 0))≤_ at sc
  have best : chordGain e≤M := by omega
  refine ⟨best,?_⟩
  intro ordinaryE
  obtain ⟨ed,zero⟩ := endpoints e l m j ev hn hs form
  change D+1≤2*h+4*δ+4 at ed
  change h+δ=0 → _ at zero
  have dist : 1≤h+δ := by
    apply Classical.byContradiction
    intro bad
    rcases zero (by omega) with hq|hu|hv
    · exact ordinaryE.1 hq
    · exact ordinaryE.2.1 hu
    · exact ordinaryE.2.2 hv
  have small : w*δ + (k-1)*h ≤ loss := by
    have mon : (k-1)*h ≤ (k-1)*h*(h+(if ev then 1 else 0)) := by
      by_cases t : h=0
      · simp [t]
      · have := Nat.mul_le_mul_left ((k-1)*h) (by omega : 1≤h+(if ev then 1 else 0))
        simpa using this
    dsimp only [loss]; omega
  have hnw : n≤16*w := hc
  have aux : w≤loss ∧ w*(D+1)≤80*loss := by
    by_cases wide : w≤k-1
    · have linear : w*(h+δ)≤loss := by
        have := Nat.mul_le_mul_right h wide
        rw [Nat.mul_add]; omega
      have one := Nat.mul_le_mul_left w dist
      have cmp := Nat.mul_le_mul_left w (by omega : D+1≤8*(h+δ))
      have finish : w*(8*(h+δ))=8*(w*(h+δ)) := by ac_rfl
      rw [finish] at cmp; simp only [Nat.mul_one] at one
      omega
    · have mlarge : w≤m := by dsimp [w];omega
      have boundK : 2*j≤k := by dsimp [j];omega
      have one : 1≤δ := by dsimp [δ,j] at *;omega
      have smallD : D≤2*n := by
        have ha := e.1.isLt; have hb := e.2.isLt
        dsimp [D,moveCost,pathDist,central];omega
      have estimate : D+1≤80*δ := by dsimp [δ];omega
      have comp := Nat.mul_le_mul_left w estimate
      rw [show w*(80*δ)=80*(w*δ) by ac_rfl] at comp
      have low := Nat.mul_le_mul_left w one
      simp only [Nat.mul_one] at low
      omega
  have mult := Nat.mul_le_mul_right (D+1) hnw
  rw [Nat.mul_assoc] at mult
  change w≤loss ∧ n*(D+1)≤1280*loss
  omega

#print axioms edge_margin
end Shortcuts
