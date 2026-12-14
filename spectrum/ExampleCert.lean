import ExampleMargin
import ExampleTransport
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Shortcuts.SmallExample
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

private theorem arithmetic (M U A B X Y G H D E : Nat) (s : A=M+U) (t : B=X+Y)
    (gap : M=U+6) (h : M≤G) (x : X≤M) (y : Y≤M)
    (k : H≤M+4100000*(2*D+E)) (j : H≤M+4100000*(2*E+D))
    (ord : X+260*(D+1)+6≤M ∨ Y+260*(E+1)+6≤M)
    (z : D≤1 ∨ X+260*(D+1)+6≤M) (w : E≤1 ∨ Y+260*(E+1)+6≤M) :
    B≤A ∧ 145040*B+6*H≤145040*A+6*G := by
  have q : B+260*(D+E)≤A := by omega
  omega

theorem at2858 {n : Nat} (hn : n=2*(591+837+1)) :
    let q := central 591 837 hn
    let u := shorter 591 837 hn
    let v := mirrorShort 591 837 hn
    FirstCertificate n (profile q u) (profile u v) 6 145040 := by
  let q := central 591 837 hn
  let u := shorter 591 837 hn
  let v := mirrorShort 591 837 hn
  let a := profile q u; let b := profile u v
  change FirstCertificate n a b 6 145040
  have gap : chordGain q=chordGain u+6 := gainGap hn
  have sg : a.solo=b.solo+6 := by
    change chordGain q+chordGain u=chordGain u+chordGain v+6
    have vEq : chordGain v=chordGain u := mirroredGain hn
    omega
  have jg : b.joint=a.joint+145040 := jointBonus hn (by decide : 591+1≤837)
  have vc := centerLegal hn (by decide : 1≤837)
  refine ⟨⟨by decide,by decide⟩,⟨q,u,vc.1,rfl⟩,⟨u,v,vc.2,rfl⟩,sg,jg,?_⟩
  intro e f legal
  have ⟨he,hf,ne⟩ := (valid_iff e f).mp legal
  by_cases far : ordinary e 591 837 hn ∨ ordinary f 591 837 hn
  · have x := sharp e hn he
    have y := sharp f hn hf
    have j := gain_cap hn f e q
    rw [joint_swap] at j
    refine arithmetic (chordGain q) (chordGain u) a.solo (profile e f).solo
      (chordGain e) (chordGain f) a.joint (profile e f).joint
      (moveCost e q) (moveCost f q) rfl rfl gap (joint_ge_single q u)
      x.1 y.1 (gain_cap hn e f q) j ?_ ?_ ?_
    · exact far.imp x.2 y.2
    · by_cases l : ordinary e 591 837 hn
      · exact Or.inr (x.2 l)
      · exact Or.inl (special_move hn e l)
    · by_cases l : ordinary f 591 837 hn
      · exact Or.inr (y.2 l)
      · exact Or.inl (special_move hn f l)
  · have known := special_profiles hn e f ne (fun h => far (Or.inl h)) (fun h => far (Or.inr h))
    change profile e f=a ∨ profile e f=b at known
    rcases known with h|h
    · rw [h]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [h]; exact ⟨by omega,Nat.le_of_eq (equal_at_crossing a b 6 145040 sg jg).symm⟩
#print axioms at2858
end Shortcuts.SmallExample
