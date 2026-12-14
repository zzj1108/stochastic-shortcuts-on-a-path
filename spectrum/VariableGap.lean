import FastThreshold
set_option autoImplicit false
namespace Shortcuts.Spectrum

/- The span, position, and comparison arguments refine the corresponding
   ones in RankGeometry, GlobalMargin, Exclusion and FastThreshold from the
   first paper. Unlike the fixed-gap case, the available span margin is now
   min l m - 2*d. The loss of d units is charged only once per layout. -/
private theorem decreasing_gap (s i k : Nat) (hk : i+k≤s) :
    Pell.twiceGap ((s : Int)-(i+k : Nat)) (i+k : Nat) ≤
    Pell.twiceGap ((s : Int)-(i : Int)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    have step := gap_step s ((i+k : Nat) : Int)
    rw [show i+(k+1)=(i+k)+1 by omega,Int.natCast_succ]
    omega

-- An explicitly linear lower bound for the loss on leaving the best span.
-- q is the odd center and u,v are the two even centers.
theorem span_separation {d : Nat} (ev : Bool) (l m : Nat) (j : Nat)
    (hm : 3≤m) (hj : j≤l+m)
    (small : 2*d ≤ min l m)
    (hgap : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2*(d : Int)) :
    6*((min l m : Nat)-2*d : Nat)*((m-j)+(j-m) : Nat) ≤
      rowScore ev (l+m : Nat) m - rowScore ev (l+m : Nat) j := by
  let s := l+m
  let w : Int := 6*((min l m : Nat)-2*d : Nat)
  have identity : (s : Int) - (m : Int) = l := by dsimp [s]; omega
  have outstep (i : Nat) (lo : m≤i) (hi : i<s) :
      rowScore ev s (i+1 : Nat) ≤ rowScore ev s i-w := by
    have dg := decreasing_gap s m (i-m) (by omega)
    rw [show m+(i-m)=i by omega, identity] at dg
    have st := adjacent_rank ev s i
    rw [Int.natCast_succ]
    dsimp [w,s] at *
    have boundM := Nat.min_le_right l m
    have boundL := Nat.min_le_left l m
    cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at st <;> omega
  have instep (i : Nat) (lo : i<m) :
      rowScore ev s i ≤ rowScore ev s (i+1 : Nat)-w := by
    have dg := decreasing_gap s i (m-1-i) (by dsimp [s];omega)
    rw [show i+(m-1-i)=m-1 by omega] at dg
    have d1 := gap_step s ((m-1 : Nat) : Int)
    have pred : ((m-1 : Nat) : Int)+1=(m : Int) := by omega
    rw [pred,identity] at d1
    have st := adjacent_rank ev s i
    rw [Int.natCast_succ]
    dsimp [w,s] at *
    have boundM := Nat.min_le_right l m
    have boundL := Nat.min_le_left l m
    cases ev <;> simp only [Bool.false_eq_true,↓reduceIte] at st <;> omega
  have above (k : Nat) (hk : m+k≤s) :
      w*(k : Int)≤rowScore ev s m-rowScore ev s (m+k : Nat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pr := ih (by omega)
      have st := outstep (m+k) (by omega) (by omega)
      rw [show m+(k+1)=m+k+1 by omega]
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  have below (k : Nat) (hk : k≤m) :
      w*(k : Int)≤rowScore ev s m-rowScore ev s (m-k : Nat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pr := ih (by omega)
      have st := instep (m-(k+1)) (by omega)
      rw [show m-(k+1)+1=m-k by omega] at st
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]; omega
  change w*((m-j)+(j-m) : Nat) ≤ _
  by_cases h : m≤j
  · have ans := above (j-m) (by dsimp [s]; omega)
    simpa only [show m-j=0 by omega,Nat.zero_add,show m+(j-m)=j by omega] using
      (show w*((m-j)+(j-m) : Nat)≤rowScore ev s m-rowScore ev s (m+(j-m) : Nat) by
        simpa only [show m-j=0 by omega,Nat.zero_add] using ans)
  · have ans := below (m-j) (by omega)
    rw [show m-(m-j)=j by omega] at ans
    simpa only [show j-m=0 by omega,Nat.add_zero] using ans

theorem loss_components {d n l m j : Nat} (e : Chord n) (ev : Bool)
    (hn : n=2*(l+m+1)) (hm : 3≤m) (hj : 1≤j) (hs : j≤l+m)
    (small : 2*d ≤ min l m)
    (hk : e.2.val=e.1.val+2*j+(if ev then 0 else 1))
    (dg : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2*(d : Int)) :
    let w := min l m-2*d
    let h := spread (l+m-j) e.1.val (if ev then 1 else 0)
    let k := e.2.val-e.1.val
    chordGain e + w*((m-j)+(j-m)) + (k-1)*h*(h+(if ev then 1 else 0))
      ≤ chordGain (trunk ev l m hn) := by
  have cross := span_separation ev l m j hm hs small dg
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

theorem edge_margin {d n l m : Nat} (e : Chord n) (hn : n=2*(l+m+1))
    (hm : 3≤m) (hc : n≤16*(min l m-2*d)) (hk : e.1.val+1<e.2.val)
    (dg : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2*(d : Int))
    (top : chordGain (shorter l m hn)≤chordGain (central l m hn)) :
    let M := chordGain (central l m hn)
    let loss := M-chordGain e
    chordGain e≤M ∧ (ordinary e l m hn →
      (min l m-2*d)≤loss ∧ n*(moveCost e (central l m hn)+1)≤1280*loss) := by
  let w := min l m-2*d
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
  have sc := loss_components e ev hn hm hj hs (by omega) form dg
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

private theorem special_cases {n l m : Nat} (hn : n=2*(l+m+1)) (e : Chord n)
    (h : ¬ordinary e l m hn) :
    e=central l m hn ∨ e=shorter l m hn ∨ e=mirrorShort l m hn := by
  by_cases hq : e=central l m hn; exact Or.inl hq
  by_cases hu : e=shorter l m hn; exact Or.inr (Or.inl hu)
  by_cases hv : e=mirrorShort l m hn; exact Or.inr (Or.inr hv)
  exact False.elim (h ⟨hq,hu,hv⟩)

private theorem special_move {n l m : Nat} (hn : n=2*(l+m+1)) (e : Chord n) (h : ¬ordinary e l m hn) :
    moveCost e (central l m hn)≤1 := by
  rcases special_cases hn e h with rfl|rfl|rfl <;>
    dsimp [moveCost,pathDist,central,shorter,mirrorShort] <;> omega

-- A path-independent arithmetic interface to the envelope comparison.
private theorem combine_margins {d : Nat} (n w D E x y loss : Nat)
    (hw : w≤x+y) (hc : n≤16*w) (hd : 1≤d) (large : 2*d≤w)
    (hD : n*D ≤ 1280*x+n) (hE : n*E ≤ 1280*y+n) (hL : x+y≤loss+d) :
    0<loss ∧ n*(2*D+E) ≤ 6000*loss := by
  have ex : n*(2*D+E)=2*(n*D)+n*E := by rw [Nat.mul_add]; congr 1; ac_rfl
  rw [ex];omega

theorem other_layout_bound {d n l m : Nat} (hn : n=2*(l+m+1)) (hm : 3≤m)
    (hc : n≤16*(min l m-2*d)) (hw : 2*d≤min l m-2*d)
    (dg : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2*(d : Int))
    (e f : Chord n) (he : e.1.val+1<e.2.val) (hf : f.1.val+1<f.2.val)
    (ord : ordinary e l m hn ∨ ordinary f l m hn)
    (hd : 1≤d) (gap : chordGain (central l m hn)=chordGain (shorter l m hn)+d) :
    let M := chordGain (central l m hn)
    let a := profile (central l m hn) (shorter l m hn)
    let z := profile e f
    z.solo < a.solo ∧ z.joint ≤ M+(6000*n)*(a.solo-z.solo) := by
  let q := central l m hn
  let M := chordGain q
  let p := profile e f
  let a := profile q (shorter l m hn)
  let L := a.solo-p.solo
  let D := moveCost e q
  let E := moveCost f q
  let x := M-chordGain e
  let y := M-chordGain f
  have eqg : M=chordGain (shorter l m hn)+d := gap
  have margin₁ := edge_margin e hn hm hc he dg (by omega)
  have margin₂ := edge_margin f hn hm hc hf dg (by omega)
  change chordGain e≤M ∧ (ordinary e l m hn → _≤x ∧ n*(D+1)≤1280*x) at margin₁
  change chordGain f≤M ∧ (ordinary f l m hn → _≤y ∧ n*(E+1)≤1280*y) at margin₂
  have hD : n*D≤1280*x+n := by
    by_cases o : ordinary e l m hn
    · have z := (margin₁.2 o).2; rw [Nat.mul_add,Nat.mul_one] at z;omega
    · have z := Nat.mul_le_mul_left n (special_move hn e o)
      change n*D≤n*1 at z;omega
  have hE : n*E≤1280*y+n := by
    by_cases o : ordinary f l m hn
    · have z := (margin₂.2 o).2; rw [Nat.mul_add,Nat.mul_one] at z;omega
    · have z := Nat.mul_le_mul_left n (special_move hn f o)
      change n*E≤n*1 at z;omega
  have far : min l m-2*d≤x+y := by
    rcases ord with o|o
    · have := (margin₁.2 o).1;omega
    · have := (margin₂.2 o).1;omega
  have solos : p.solo=chordGain e+chordGain f := rfl
  have initial : a.solo=M+chordGain (shorter l m hn) := rfl
  have loss : x+y≤L+d := by dsimp only [x,y,L];omega
  obtain ⟨pos,factor⟩ := combine_margins n _ D E x y L far hc hd hw hD hE loss
  have hk := (totalStability e f q).1
  have count : p.joint ≤ M + n*(n*(2*D+E)) := by
    change _-total (bothDist e f)≤(_-total (relax pathDist q.1 q.2))+_
    change total (relax pathDist q.1 q.2)≤total (bothDist e f)+n*(n*(2*D+E)) at hk
    omega
  have mul := Nat.mul_le_mul_left n factor
  rw [show n*(6000*L)=(6000*n)*L by ac_rfl] at mul
  change p.solo<a.solo ∧ p.joint≤M+(6000*n)*L
  dsimp only [L] at pos;omega

theorem variable_certificate {n l m d : Nat} (hn : n=2*(l+m+1)) (hm : 3≤m)
    (hc : n≤16*(min l m-2*d)) (hd : 1≤d) (hw : 2*d≤min l m-2*d) (large : (6000*n)*d<(l+1)*(m-l-1))
    (hml : l+1≤m) (dg : Pell.twiceGap l m=2*(d : Int))
    (gap : chordGain (central l m hn)=chordGain (shorter l m hn)+d) :
    let q := central l m hn
    let u := shorter l m hn
    let v := mirrorShort l m hn
    FirstCertificate n (profile q u) (profile u v) d ((l+1)*(m-l-1)) := by
  let q := central l m hn; let u := shorter l m hn; let v := mirrorShort l m hn
  let a := profile q u; let b := profile u v
  let J := (l+1)*(m-l-1)
  change FirstCertificate n a b d J
  have sg : a.solo=b.solo+d := by
    change chordGain q+chordGain u=chordGain u+chordGain v+d
    have vEq : chordGain v=chordGain u := mirroredGain hn
    change chordGain q=chordGain u+d at gap;omega
  have jg : b.joint=a.joint+J := jointBonus hn hml
  have vc := centerLegal hn (by omega : 1≤m)
  refine ⟨⟨hd,by dsimp [J];omega⟩,⟨q,u,vc.1,rfl⟩,⟨u,v,vc.2,rfl⟩,sg,jg,?_⟩
  intro e f legal
  have ⟨he,hf,ne⟩ := (valid_iff e f).mp legal
  by_cases far : ordinary e l m hn ∨ ordinary f l m hn
  · let p := profile e f
    have ⟨s,t⟩ := other_layout_bound hn hm hc hw (by omega) e f he hf far hd gap
    change p.solo<a.solo at s
    change p.joint≤chordGain q+(6000*n)*(a.solo-p.solo) at t
    have tq : chordGain q≤a.joint := joint_ge_single q u
    have cmp := Nat.mul_le_mul_right (a.solo-p.solo) (Nat.le_of_lt large)
    change (6000*n)*d*(a.solo-p.solo) ≤ J*(a.solo-p.solo) at cmp
    have prod := Nat.mul_le_mul_left d (Nat.le_trans t
        (Nat.add_le_add_right tq ((6000*n)*(a.solo-p.solo))))
    rw [Nat.mul_add, show d * (6000*n*(a.solo-p.solo)) =
        6000*n*d*(a.solo-p.solo) by ac_rfl] at prod
    have cancel : J*(a.solo-p.solo)+J*p.solo=J*a.solo := by
      rw [←Nat.mul_add,show a.solo-p.solo+p.solo=a.solo by omega]
    change p.solo≤a.solo ∧ J*p.solo+d*p.joint≤J*a.solo+d*a.joint
    omega
  · have known := special_profiles hn e f ne (fun h => far (Or.inl h)) (fun h => far (Or.inr h))
    change profile e f=a ∨ profile e f=b at known
    rcases known with h|h
    · rw [h]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [h]; exact ⟨by omega,Nat.le_of_eq (equal_at_crossing a b d J sg jg).symm⟩


#print axioms variable_certificate
end Shortcuts.Spectrum
