import GlobalMargin
import Reflection
import Thresholds
set_option autoImplicit false
namespace Shortcuts

theorem singles {n : Nat} (e f : Chord n) : (profile e f).solo=chordGain e+chordGain f := rfl
private theorem eqProfile {a b : Profile} (s : a.solo=b.solo) (t : a.joint=b.joint) : a=b := by
  cases a; cases b; simp_all
theorem profile_swap {n : Nat} (e f : Chord n) : profile e f=profile f e :=
  eqProfile (by simp only [singles,Nat.add_comm]) (joint_swap e f)

private theorem special_cases {n l m : Nat} (hn : n=2*(l+m+1)) (e : Chord n)
    (h : ¬ordinary e l m hn) :
    e=central l m hn ∨ e=shorter l m hn ∨ e=mirrorShort l m hn := by
  by_cases hq : e=central l m hn; exact Or.inl hq
  by_cases hu : e=shorter l m hn; exact Or.inr (Or.inl hu)
  by_cases hv : e=mirrorShort l m hn; exact Or.inr (Or.inr hv)
  exact False.elim (h ⟨hq,hu,hv⟩)

private theorem classify {α β : Type} (F : α → α → β) (sw : ∀ x y, F x y=F y x)
    (q u v e f : α) (eqv : F q v=F q u) (ne : e≠f)
    (he : e=q ∨ e=u ∨ e=v) (hf : f=q ∨ f=u ∨ f=v) :
    F e f=F q u ∨ F e f=F u v := by
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl
  all_goals first | exact False.elim (ne rfl) | exact Or.inl rfl | exact Or.inr rfl |
    exact Or.inl eqv | exact Or.inl (sw ..) | exact Or.inr (sw ..) | exact Or.inl ((sw ..).trans eqv)

theorem special_profiles {n l m : Nat} (hn : n=2*(l+m+1)) (e f : Chord n)
    (ne : e≠f) (he : ¬ordinary e l m hn) (hf : ¬ordinary f l m hn) :
    profile e f=profile (central l m hn) (shorter l m hn) ∨
    profile e f=profile (shorter l m hn) (mirrorShort l m hn) := by
  have equal : profile (central l m hn) (mirrorShort l m hn)=
      profile (central l m hn) (shorter l m hn) :=
    eqProfile (by rw [singles,singles,mirroredGain]) (central_reflection hn).symm
  exact classify profile profile_swap _ _ _ e f equal ne (special_cases hn e he) (special_cases hn f hf)

private theorem special_move {n l m : Nat} (hn : n=2*(l+m+1)) (e : Chord n) (h : ¬ordinary e l m hn) :
    moveCost e (central l m hn)≤1 := by
  rcases special_cases hn e h with rfl|rfl|rfl <;>
    dsimp [moveCost,pathDist,central,shorter,mirrorShort] <;> omega

-- A path-independent arithmetic interface to the envelope comparison.
private theorem combine_margins (n w D E x y loss : Nat)
    (hw : w≤x+y) (hc : n≤16*w) (large : 2≤w)
    (hD : n*D ≤ 1280*x+n) (hE : n*E ≤ 1280*y+n) (hL : x+y≤loss+1) :
    0<loss ∧ n*(2*D+E) ≤ 6000*loss := by
  have ex : n*(2*D+E)=2*(n*D)+n*E := by rw [Nat.mul_add]; congr 1; ac_rfl
  rw [ex];omega

theorem other_layout_bound {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 3≤m)
    (hc : n≤16*(min l m-2)) (hw : 2≤min l m-2)
    (dg : 0≤Pell.twiceGap l m ∧ Pell.twiceGap l m≤2)
    (e f : Chord n) (he : e.1.val+1<e.2.val) (hf : f.1.val+1<f.2.val)
    (ord : ordinary e l m hn ∨ ordinary f l m hn)
    (d : Nat) (hd : d≤1) (gap : chordGain (central l m hn)=chordGain (shorter l m hn)+d) :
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
  have far : min l m-2≤x+y := by
    rcases ord with o|o
    · have := (margin₁.2 o).1;omega
    · have := (margin₂.2 o).1;omega
  have solos : p.solo=chordGain e+chordGain f := rfl
  have initial : a.solo=M+chordGain (shorter l m hn) := rfl
  have loss : x+y≤L+1 := by dsimp only [x,y,L];omega
  obtain ⟨pos,factor⟩ := combine_margins n _ D E x y L far hc hw hD hE loss
  have hk := (totalStability e f q).1
  have count : p.joint ≤ M + n*(n*(2*D+E)) := by
    change _-total (bothDist e f)≤(_-total (relax pathDist q.1 q.2))+_
    change total (relax pathDist q.1 q.2)≤total (bothDist e f)+n*(n*(2*D+E)) at hk
    omega
  have mul := Nat.mul_le_mul_left n factor
  rw [show n*(6000*L)=(6000*n)*L by ac_rfl] at mul
  change p.solo<a.solo ∧ p.joint≤M+(6000*n)*L
  dsimp only [L] at pos;omega

#print axioms other_layout_bound
end Shortcuts
