import SharpStability
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Shortcuts
namespace Cert
def wingVal (k : Nat) := let m:=k/2; if k%2=0 then m*m else m*(m+1)
def coreVal (k : Nat) := let m:=k/2; if k%2=0 then m*(m+1)*(2*m+1)/6 else m*(m+1)*(m+2)/3
theorem fastTerms (k : Nat) : wingVal k=wing k ∧ coreVal k=interior k := by
  let m:=k/2
  by_cases ev : k%2=0
  · have eq : k=2*m := by dsimp [m];omega
    have w:=wings_even m;have v:=inner_even m
    unfold wingVal coreVal;simp only [if_pos ev];change m*m=wing k ∧ _=interior k
    rw [←eq] at w v;change m*m=wing k ∧ m*(m+1)*(2*m+1)/6=interior k
    exact ⟨w.symm,by rw [←eq,←v];omega⟩
  · have eq : k=2*m+1 := by dsimp [m];omega
    have w:=wings_odd m;have v:=inner_odd m
    unfold wingVal coreVal;simp only [if_neg ev];change m*(m+1)=wing k ∧ _=interior k
    rw [←eq] at w v;change m*(m+1)=wing k ∧ m*(m+1)*(m+2)/3=interior k
    exact ⟨w.symm,by rw [←v];omega⟩

def cover (test : Nat → Nat → Bool) (lo hi : Nat) : Nat → Bool
  | 0 => test lo hi
  | fuel+1 => test lo hi || (lo<hi && cover test lo ((lo+hi)/2) fuel &&
      cover test ((lo+hi)/2+1) hi fuel)
theorem cover_ok (test : Nat → Nat → Bool) (P : Nat → Prop)
    (good : ∀ l r, test l r=true → ∀ x,l≤x → x≤r → P x)
    (fuel lo hi : Nat) (h : cover test lo hi fuel=true) (x : Nat) (xl : lo≤x) (xr : x≤hi) : P x := by
  induction fuel generalizing lo hi with
  | zero => exact good lo hi h x xl xr
  | succ fuel ih =>
    unfold cover at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨⟨_,left⟩,right⟩
    · exact good lo hi h x xl xr
    · by_cases mid : x≤(lo+hi)/2
      · exact ih _ _ left xl mid
      · exact ih _ _ right (by omega) xr

def gainUpper (n k l r : Nat) :=
  let s:=n-1-k
  min (s*s/4) (r*(s-l))*(k-1)+s*wingVal k+coreVal k
def moveUpper (A B k l r : Nat) := (r-A)+(A-l)+(r+k-B)+(B-(l+k))
def special (A B a b : Nat) := (a==A && b==B) || (a==A && b+1==B) || (a==A+1 && b==B)
def marginTest (n A B M J R k l r : Nat) :=
  (l==r && special A B l (l+k)) ||
   decide (J*(gainUpper n k l r+1)+(n*(n-1)/2)*(moveUpper A B k l r+1)+R≤J*M)
def rowTest (n A B M J R depth k : Nat) :=
  cover (marginTest n A B M J R k) 0 (n-1-k) depth
def fullTest (n A B M J R depth : Nat) :=
  cover (fun l r => l==r && rowTest n A B M J R depth l) 2 (n-1) depth

private theorem squareCap (a r : Nat) : a*r≤(a+r)*(a+r)/4 := by
  by_cases h : a≤r
  · let d:=r-a
    have eq : r=a+d := by dsimp [d];omega
    have id : (a+r)*(a+r)=4*(a*r)+d*d := by rw [eq];natPoly
    omega
  · let d:=a-r
    have eq : a=r+d := by dsimp [d];omega
    have id : (a+r)*(a+r)=4*(a*r)+d*d := by rw [eq];natPoly
    omega

theorem checked {n A B M J R depth : Nat} (pass : fullTest n A B M J R depth=true)
    (q e : Chord n) (qa : q.1.val=A) (qb : q.2.val=B) (leg : legalSingle e)
    (ord : special A B e.1.val e.2.val=false) :
    J*(chordGain e+1)+(n*(n-1)/2)*(moveCost e q+1)+R≤J*M := by
  let k := e.2.val-e.1.val;let a:=e.1.val;let t:=n-1-e.2.val;let s:=n-1-k
  have h := e.2.isLt
  have kg : 2≤k ∧ k≤n-1 ∧ a≤s ∧ a+k=e.2.val ∧ a+t=s := by
    unfold legalSingle at leg;dsimp [k,a,s,t];omega
  have row : rowTest n A B M J R depth k=true := by
    apply cover_ok (fun l r => l==r && rowTest n A B M J R depth l) (fun x=>rowTest n A B M J R depth x=true) _ depth 2 (n-1) pass k kg.1 kg.2.1
    intro l r pe x lo hi;simp only [Bool.and_eq_true,beq_iff_eq] at pe
    have eq : x=l := by omega
    simpa [eq] using pe.2
  have existsBox : ∃ l r,l≤a ∧ a≤r ∧ marginTest n A B M J R k l r=true := by
    apply cover_ok (marginTest n A B M J R k) (fun x=> ∃ l r,l≤x ∧ x≤r ∧ marginTest n A B M J R k l r=true) _ depth 0 s row a (by omega) kg.2.2.1
    intro l r pe x lo hi;exact ⟨l,r,lo,hi,pe⟩
  obtain ⟨l,r,lo,hi,yes⟩ := existsBox
  have sp : special A B a (a+k)=false := by simpa only [kg.2.2.2.1,a] using ord
  unfold marginTest at yes
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  rcases yes with ⟨eq,hs⟩|v
  · have eq2 : a=l := by omega
    rw [←eq2,sp] at hs;contradiction
  · have prod := squareCap a t
    rw [kg.2.2.2.2] at prod
    have atail : t≤s-l := by omega
    have prod2 := Nat.mul_le_mul hi atail
    have pp : a*t≤min (s*s/4) (r*(s-l)) := by omega
    have gg := singleGain_formula e.1 e.2 (by unfold legalSingle at leg;change e.1.val≤e.2.val;omega)
    change chordGain e=a*t*(k-1)+(a+t)*wing k+interior k at gg
    have bounded := Nat.mul_le_mul_right (k-1) pp
    have gain : chordGain e≤gainUpper n k l r := by
      unfold gainUpper;rw [(fastTerms k).1,(fastTerms k).2]
      change chordGain e≤min (s*s/4) (r*(s-l))*(k-1)+s*wing k+interior k
      rw [kg.2.2.2.2] at gg;omega
    have move : moveCost e q≤moveUpper A B k l r := by
      unfold moveCost pathDist moveUpper;rw [qa,qb,←kg.2.2.2.1]
      change (a-A+(A-a))+(a+k-B+(B-(a+k)))≤_;omega
    have mg:=Nat.mul_le_mul_left J (Nat.succ_le_succ gain)
    have md:=Nat.mul_le_mul_left (n*(n-1)/2) (Nat.succ_le_succ move)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add mg md) R) v
end Cert
end Shortcuts

