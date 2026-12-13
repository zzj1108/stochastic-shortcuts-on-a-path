import FiniteMargin
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcuts
private theorem marginOrd {n l m : Nat} (hn : n=2*(l+m+1)) (e : Chord n) :
    ordinary e l m hn ↔ Cert.special l (l+2*m+1) e.1.val e.2.val=false := by
  have neq (x y : Chord n) : x≠y ↔ x.1.val≠y.1.val ∨ x.2.val≠y.2.val := by
    constructor
    · intro h;by_cases ha : x.1.val=y.1.val
      · right;intro hb;exact h (Prod.ext (Fin.ext ha) (Fin.ext hb))
      · exact Or.inl ha
    · intro h eq;subst y;rcases h with h|h <;> exact h rfl
  have cv : ∀ b : Bool, b=false ↔ ¬b=true := by intro b;cases b <;> decide
  rw [cv]
  simp only [ordinary,neq,central,shorter,mirrorShort,Cert.special,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq]
  omega

private theorem moveSmall {n l m : Nat} (hn : n=2*(l+m+1)) (e : Chord n)
    (no : ¬ordinary e l m hn) :
    moveCost e (central l m hn)≤1 := by
  by_cases q : e=central l m hn
  · rw [q];dsimp [moveCost,pathDist];omega
  by_cases u : e=shorter l m hn
  · rw [u];dsimp [moveCost,pathDist,central,shorter];omega
  have v : e=mirrorShort l m hn := Classical.byContradiction (fun ne=>no ⟨q,u,ne⟩)
  rw [v];dsimp [moveCost,pathDist,central,mirrorShort];omega

theorem checkedFast {n l m J M R depth : Nat} (hn : n=2*(l+m+1)) (hm : l+1<m)
    (je : J=(l+1)*(m-l-1)) (me : M=chordGain (central l m hn))
    (gap : chordGain (central l m hn)=chordGain (shorter l m hn)+1)
    (test : Cert.fullTest n l (l+2*m+1) M J R depth=true) :
    FirstCertificate n (profile (central l m hn) (shorter l m hn))
      (profile (shorter l m hn) (mirrorShort l m hn)) 1 J := by
  let q := central l m hn;let u := shorter l m hn;let v := mirrorShort l m hn
  let a := profile q u;let b := profile u v;let B := n*(n-1)/2
  have jp : 0<J := by rw [je];exact Nat.mul_pos (by omega) (by omega)
  have mq : chordGain q=M := me.symm
  change chordGain q=chordGain u+1 at gap
  have vs : chordGain v=chordGain u := mirroredGain hn
  have ss : a.solo=b.solo+1 := by dsimp only [a,b];simp only [singles];omega
  have jj : b.joint=a.joint+J := by rw [je];exact jointBonus hn (by omega)
  have sa : a.solo+1=M+M := by dsimp only [a];rw [singles];omega
  have ta : M≤a.joint := by rw [←mq];exact joint_ge_single q u
  have ve := centerLegal hn (by omega : 1≤m)
  refine ⟨⟨by decide,jp⟩,⟨q,u,ve.1,rfl⟩,⟨u,v,ve.2,rfl⟩,ss,jj,?_⟩
  intro e f leg
  change (profile e f).solo≤a.solo ∧ score (profile e f) 1 J≤score a 1 J
  obtain ⟨he,hf,ne⟩ := (valid_iff ..).mp leg
  have margin (i : Chord n) (h : legalSingle i) (ord : ordinary i l m hn) :
      J*chordGain i+J+B*moveCost i q+B≤J*M := by
    have z := Cert.checked test q i rfl rfl h ((marginOrd hn i).mp ord)
    change J*(chordGain i+1)+B*(moveCost i q+1)+R≤J*M at z
    simp only [Nat.mul_add,Nat.mul_one] at z;omega
  have weak (i : Chord n) (h : legalSingle i) :
      J*chordGain i+B*moveCost i q≤J*M+B := by
    by_cases ord : ordinary i l m hn
    · have z := margin i h ord;omega
    · have d := moveSmall hn i ord
      change moveCost i q≤1 at d
      have bnd : chordGain i≤M := by
        by_cases eq : i=q
        · rw [eq,mq];omega
        by_cases eu : i=u
        · rw [eu];omega
        have ev : i=v := Classical.byContradiction (fun nv=>ord ⟨eq,eu,nv⟩)
        rw [ev];omega
      have d1 := Nat.mul_le_mul_left B d
      have g1 := Nat.mul_le_mul_left J bnd
      omega
  by_cases far : ordinary e l m hn ∨ ordinary f l m hn
  · have sum : J*chordGain e+J*chordGain f+J+B*moveCost e q+B*moveCost f q≤J*M+J*M := by
      rcases far with x|x
      · have m1:=margin e he x;have m2:=weak f hf;omega
      · have m1:=margin f hf x;have m2:=weak e he;omega
    have eq := congrArg (J*·) sa
    simp only [Nat.mul_add,Nat.mul_one] at eq
    have ss : J*(chordGain e+chordGain f)≤J*a.solo := by rw [Nat.mul_add];omega
    have up := sharp_total q e f
    change (profile e f).joint≤chordGain q+B*(moveCost e q+moveCost f q) at up
    rw [mq,Nat.mul_add] at up
    refine ⟨Nat.le_of_mul_le_mul_left ss jp,?_⟩
    change J*(chordGain e+chordGain f)+1*(profile e f).joint≤J*a.solo+1*a.joint
    rw [Nat.mul_add];omega
  · have known := special_profiles hn e f ne (fun h=>far (Or.inl h)) (fun h=>far (Or.inr h))
    change profile e f=a ∨ profile e f=b at known
    rcases known with eq|eq
    · rw [eq];exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [eq];exact ⟨by omega,Nat.le_of_eq (equal_at_crossing a b 1 J ss jj).symm⟩

theorem cert212 : Cert.fullTest 212 43 168 648520 792 2788 11=true := by decide
theorem cert1226 : Cert.fullTest 1226 253 972 126905782 26670 8019340 11=true := by decide

theorem first212 :
    FirstCertificate 212 (profile (central 43 62 rfl) (shorter 43 62 rfl))
      (profile (shorter 43 62 rfl) (mirrorShort 43 62 rfl)) 1 792 := by
  apply checkedFast (n:=212) (l:=43) (m:=62) (J:=792) rfl (by decide) (by decide) (M:=648520) (R:=2788) (depth:=11)
  · rw [centralGain];decide
  · rw [centralGain,shorterGain];decide
  · exact cert212
theorem first1226 :
    FirstCertificate 1226 (profile (central 253 359 rfl) (shorter 253 359 rfl))
      (profile (shorter 253 359 rfl) (mirrorShort 253 359 rfl)) 1 26670 := by
  apply checkedFast (n:=1226) (l:=253) (m:=359) (J:=26670) rfl (by decide) (by decide) (M:=126905782) (R:=8019340) (depth:=11)
  · rw [centralGain];decide
  · rw [centralGain,shorterGain];decide
  · exact cert1226
#print axioms first212
#print axioms first1226
end Shortcuts

