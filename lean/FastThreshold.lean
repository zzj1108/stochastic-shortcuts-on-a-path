import Exclusion
import OrbitBounds
set_option autoImplicit false
namespace Shortcuts

-- Integer certificate for the first actual crossing. The last field is a
-- universal quantifier over all legal placements, including noncentral ones.
structure FirstCertificate (n : Nat) (a b : Profile) (L H : Nat) : Prop where
  positive : 0<L ∧ 0<H
  attainA : ∃ e f : Chord n, valid e f=true ∧ profile e f=a
  attainB : ∃ e f : Chord n, valid e f=true ∧ profile e f=b
  soloDiff : a.solo=b.solo+L
  jointDiff : b.joint=a.joint+H
  envelope : ∀ e f : Chord n, valid e f=true →
    (profile e f).solo≤a.solo ∧ score (profile e f) L H≤score a L H

theorem FirstCertificate.before {n L H : Nat} {a b : Profile} (h : FirstCertificate n a b L H)
    (e f : Chord n) (legal : valid e f=true) (on off : Nat) (early : on*H≤off*L) :
    score (profile e f) on off≤score a on off :=
  early_interval a _ L H on off h.positive.1 (h.envelope e f legal).1 (h.envelope e f legal).2 early

theorem FirstCertificate.after {n L H : Nat} {a b : Profile} (h : FirstCertificate n a b L H)
    (on off : Nat) (late : off*L<on*H) : score a on off<score b on off := by
  have eq := (crossover a b L H on off h.soloDiff h.jointDiff).2
  omega

theorem FirstCertificate.tie {n L H : Nat} {a b : Profile} (h : FirstCertificate n a b L H) :
    score a L H=score b L H := equal_at_crossing _ _ _ _ h.soloDiff h.jointDiff

theorem valid_iff {n : Nat} (e f : Chord n) :
    valid e f=true ↔ e.1.val+1<e.2.val ∧ f.1.val+1<f.2.val ∧ e≠f := by
  simp [valid,and_assoc]

theorem centerLegal {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 1≤m) :
    valid (central l m hn) (shorter l m hn)=true ∧
    valid (shorter l m hn) (mirrorShort l m hn)=true := by
  have neq (a b c d : Fin n) (h : a.val≠c.val ∨ b.val≠d.val) : (a,b)≠(c,d) := by
    intro eq; cases eq;omega
  constructor <;> rw [valid_iff]
  · refine ⟨?_,?_,neq _ _ _ _ (Or.inr ?_)⟩ <;> dsimp [central,shorter] <;> omega
  · refine ⟨?_,?_,neq _ _ _ _ (Or.inl ?_)⟩ <;> dsimp [mirrorShort,shorter] <;> omega

theorem jointBonus {n l m : Nat} (hn : n=2*(l+m+1)) (hm : l+1≤m) :
    (profile (shorter l m hn) (mirrorShort l m hn)).joint =
    (profile (central l m hn) (shorter l m hn)).joint + (l+1)*(m-l-1) := by
  have h := joint_difference hn (by omega : 0<m)
  dsimp only at h
  have eq : m*(l+1)=(l+1)*(m-l-1)+(l+1)*(l+1) := by
    rw [←Nat.mul_add,show m-l-1+(l+1)=m by omega,Nat.mul_comm]
  rw [eq] at h;omega

theorem fast_certificate {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 3≤m)
    (hc : n≤16*(min l m-2)) (hw : 2≤min l m-2) (large : 6000*n<(l+1)*(m-l-1))
    (hml : l+1≤m) (dg : Pell.twiceGap l m=2)
    (gap : chordGain (central l m hn)=chordGain (shorter l m hn)+1) :
    let q := central l m hn
    let u := shorter l m hn
    let v := mirrorShort l m hn
    FirstCertificate n (profile q u) (profile u v) 1 ((l+1)*(m-l-1)) := by
  let q := central l m hn; let u := shorter l m hn; let v := mirrorShort l m hn
  let a := profile q u; let b := profile u v
  let J := (l+1)*(m-l-1)
  change FirstCertificate n a b 1 J
  have sg : a.solo=b.solo+1 := by
    change chordGain q+chordGain u=chordGain u+chordGain v+1
    have vEq : chordGain v=chordGain u := mirroredGain hn
    change chordGain q=chordGain u+1 at gap;omega
  have jg : b.joint=a.joint+J := jointBonus hn hml
  have vc := centerLegal hn (by omega : 1≤m)
  refine ⟨⟨by decide,by dsimp [J];omega⟩,⟨q,u,vc.1,rfl⟩,⟨u,v,vc.2,rfl⟩,sg,jg,?_⟩
  intro e f legal
  have ⟨he,hf,ne⟩ := (valid_iff e f).mp legal
  by_cases far : ordinary e l m hn ∨ ordinary f l m hn
  · let p := profile e f
    have ⟨s,t⟩ := other_layout_bound hn hm hc hw (by omega) e f he hf far 1 (by decide) gap
    change p.solo<a.solo at s
    change p.joint≤chordGain q+(6000*n)*(a.solo-p.solo) at t
    have tq : chordGain q≤a.joint := joint_ge_single q u
    have cmp := Nat.mul_le_mul_right (a.solo-p.solo) (Nat.le_of_lt large)
    change (6000*n)*(a.solo-p.solo) ≤ J*(a.solo-p.solo) at cmp
    have cancel : J*(a.solo-p.solo)+J*p.solo=J*a.solo := by
      rw [←Nat.mul_add,show a.solo-p.solo+p.solo=a.solo by omega]
    change p.solo≤a.solo ∧ J*p.solo+1*p.joint≤J*a.solo+1*a.joint
    omega
  · have known := special_profiles hn e f ne (fun h => far (Or.inl h)) (fun h => far (Or.inr h))
    change profile e f=a ∨ profile e f=b at known
    rcases known with h|h
    · rw [h]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [h]; exact ⟨by omega,Nat.le_of_eq (equal_at_crossing a b 1 J sg jg).symm⟩

theorem fast_orbit_first (i : Nat) (hi : 200000≤i) :
    let z := Pell.orbit (21,15) i
    let l := (Pell.leftTail z).toNat
    let m := (Pell.halfSpan z).toNat
    let n := 2*(l+m+1)
    let q := central (n:=n) l m rfl
    let u := shorter (n:=n) l m rfl
    let v := mirrorShort (n:=n) l m rfl
    FirstCertificate n (profile q u) (profile u v) 1 ((l+1)*(m-l-1)) := by
  dsimp only
  have par := Pell.orbit_large (21,15) (Or.inr rfl) i hi
  dsimp only at par
  have gap := (orbit_graph_gap (21,15) (Or.inr rfl) i).2
  have d := (Pell.gap_sequences i).2
  have pos := Pell.positive_orbit (21,15) (by decide) (by decide) i
  let z := Pell.orbit (21,15) i
  change 0<z.1 ∧ 0<z.2 at pos
  have pl : 0≤Pell.leftTail z := by unfold Pell.leftTail;omega
  have pm : 0≤Pell.halfSpan z := by unfold Pell.halfSpan;omega
  apply fast_certificate rfl par.2.1 par.2.2.2.1 par.2.2.1 par.2.2.2.2.2.1 (by omega)
  · change Pell.twiceGap ((Pell.leftTail z).toNat : Int) ((Pell.halfSpan z).toNat : Int)=2
    simpa only [Int.toNat_of_nonneg pl,Int.toNat_of_nonneg pm] using d
  · simpa using gap

#print axioms fast_orbit_first
#print axioms FirstCertificate.before
#print axioms FirstCertificate.after
end Shortcuts
