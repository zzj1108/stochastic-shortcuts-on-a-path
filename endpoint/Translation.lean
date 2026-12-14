import EndpointBound
import FastThreshold
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Shortcuts

def leftShift {n : Nat} (q : Chord n) (h : Nat) : Chord n :=
  (⟨q.1.val-h,by have := q.1.isLt;omega⟩,⟨q.2.val-h,by have := q.2.isLt;omega⟩)

theorem shift_legal {n : Nat} (q : Chord n) (hq : legalSingle q) (h : Nat) (hpos : 0<h)
    (hl : h≤q.1.val) : valid q (leftShift q h)=true := by
  apply (valid_iff ..).mpr
  refine ⟨hq,?_,?_⟩
  · dsimp [leftShift];unfold legalSingle at hq;omega
  · intro eq
    have p := congrArg (fun e : Chord n => e.1.val) eq
    change q.1.val=q.1.val-h at p;omega

theorem shift_loss {n : Nat} (q : Chord n) (hq : bestSingle q) (h : Nat) (hl : h≤q.1.val) :
    chordGain q ≤ chordGain (leftShift q h)+n*(h*(h+1)) := by
  let e := leftShift q h;let a := q.1.val; let r := tailR q;let k := span q
  have leg := hq.1;have hb := q.2.isLt
  have hlen : e.2.val-e.1.val=k := by dsimp [e,leftShift,k,span,legalSingle] at *;omega
  have hr : n-1-e.2.val=r+h := by dsimp [e,leftShift,r,tailR,legalSingle] at *;omega
  have hsum : e.1.val+(r+h)=a+r := by dsimp [e,leftShift,a];omega
  have sq := singleGain_formula q.1 q.2 (by unfold legalSingle at leg; change q.1.val≤q.2.val;omega)
  have ord : e.1.val≤e.2.val := by change q.1.val-h≤q.2.val-h;unfold legalSingle at leg;omega
  have se := singleGain_formula e.1 e.2 ord
  dsimp only at se;rw [hlen,hr,hsum] at se
  dsimp only at sq
  change chordGain q=a*r*(k-1)+(a+r)*wing k+interior k at sq
  change chordGain e=(a-h)*(r+h)*(k-1)+(a+r)*wing k+interior k at se
  have bal := best_balanced q hq
  change -1≤(a : Int)-r ∧ (a : Int)-r≤1 at bal
  have ab : a≤r+1 ∧ r≤a+1 := by omega
  have id : a*r+h*a=(a-h)*(r+h)+(h*r+h*h) := by
    let b := a-h
    have ea : a=b+h := by dsimp [b,a];omega
    change a*r+h*a=b*(r+h)+(h*r+h*h)
    rw [ea];natPoly
  have rhs := Nat.mul_le_mul_left h ab.2
  rw [Nat.mul_add,Nat.mul_one] at rhs
  have bp : a*r ≤ (a-h)*(r+h)+h*(h+1) := by rw [Nat.mul_add h h 1,Nat.mul_one];omega
  have mul := Nat.mul_le_mul_right (k-1) bp
  rw [Nat.add_mul] at mul
  have cap := Nat.mul_le_mul_left (h*(h+1)) (by dsimp [k,span];omega : k-1≤n)
  rw [Nat.mul_comm _ n] at cap
  change chordGain q≤chordGain e+n*(h*(h+1));omega

private def finSum {n : Nat} (f : Fin n → Nat) := ((List.finRange n).map f).sum

private theorem finLE {n : Nat} (f g : Fin n → Nat) (h : ∀ i,f i≤g i) : finSum f≤finSum g := by
  unfold finSum
  generalize List.finRange n=l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h x) ih

private theorem finPlus {n : Nat} (f g : Fin n → Nat) :
    finSum (fun x => f x+g x)=finSum f+finSum g := by
  unfold finSum
  generalize List.finRange n=l
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];omega

private theorem finScale {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c*f i)=c*finSum f := by
  unfold finSum
  generalize List.finRange n=l
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem shift_bonus {n : Nat} (q : Chord n) (hq : bestSingle q) (h : Nat)
    (hn : 1024*(h+1)≤n) :
    let X := profile q (leftShift q h)
    (n*n)*h ≤ 1024*(X.joint-chordGain q) := by
  let e := leftShift q h
  let a := q.1.val;let b := q.2.val;let k := span q
  let lo := a+k/2+1
  let hi := b-h
  have interior := best_interior q hq (by omega)
  have bal := best_balanced q hq
  have leg := hq.1;have hb := q.2.isLt
  change n≤8*k ∧ n≤8*(n-1-k) at interior
  change -1≤(a : Int)-(tailR q : Int) ∧ (a : Int)-(tailR q : Int)≤1 at bal
  have bk : b=a+k := by dsimp [a,b,k,span,legalSingle] at *;omega
  have sum : a+tailR q=n-1-k := by dsimp [a,k,span,tailR,legalSingle] at *;omega
  have wide : h≤a ∧ lo<hi ∧ hi<n ∧ n≤32*(a-h+1) ∧ n≤32*(hi-lo) := by
    dsimp [lo,hi,b] at *;omega
  let F (x : Fin n) := if x.val≤a-h then 1 else 0
  let G (y : Fin n) := if lo<y.val ∧ y.val≤hi then 1 else 0
  let old := relax pathDist q.1 q.2;let newd := bothDist q e
  have point (x y : Fin n) :
      (if x<y then newd x y else 0)+(h*F x)*G y≤(if x<y then old x y else 0) := by
    have cheap : newd x y≤old x y := Nat.min_le_left _ _
    by_cases hx : x.val≤a-h <;> by_cases hy : lo<y.val ∧ y.val≤hi
    · have hxy : x<y := by change x.val<y.val;dsimp [lo] at hy;omega
      simp only [F,G,if_pos hx,if_pos hy,if_pos hxy,Nat.mul_one]
      have top : newd x y ≤ old x e.1+1+old e.2 y := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
      have t₁ : old x e.1≤pathDist x e.1 := Nat.min_le_left _ _
      have t₂ : old e.2 y≤pathDist e.2 y := Nat.min_le_left _ _
      have best : old x y = (a-x.val)+1+(b-y.val) := by
        have loxy : a+(b-a)/2+1<y.val := hy.1
        have hiy : y.val≤b-h := hy.2
        change min ((x.val-y.val)+(y.val-x.val))
          (min (((x.val-a)+(a-x.val))+1+((b-y.val)+(y.val-b)))
               (((x.val-b)+(b-x.val))+1+((a-y.val)+(y.val-a)))) = _
        have xa : x.val≤a := by omega
        have aby : a≤y.val ∧ y.val≤b := by omega
        have xyb : x.val≤y.val ∧ x.val≤b := by omega
        rw [Nat.sub_eq_zero_of_le xyb.1,Nat.sub_eq_zero_of_le xa,Nat.sub_eq_zero_of_le aby.2,
          Nat.sub_eq_zero_of_le xyb.2,Nat.sub_eq_zero_of_le aby.1]
        simp only [Nat.zero_add,Nat.add_zero]
        omega
      rw [best]
      change old x e.1≤(x.val-(a-h))+((a-h)-x.val) at t₁
      change old e.2 y≤((b-h)-y.val)+(y.val-(b-h)) at t₂
      dsimp [hi] at hy;omega
    all_goals simp [F,G,hx,hy];split <;> omega
  have inner (x : Fin n) := finLE _ _ (point x)
  simp only [finPlus,finScale] at inner
  have sumB := finLE _ _ inner
  simp only [finPlus] at sumB
  have factor : finSum (fun x => h*F x*finSum G)=(h*finSum G)*finSum F := by
    rw [←finScale];congr 1;funext x;ac_rfl
  rw [factor] at sumB
  have countF : finSum F=a-h+1 := by
    unfold finSum F
    rw [fin_to_prefix n (fun i => if i≤a-h then 1 else 0)]
    have eq : (fun i : Nat => if i≤a-h then 1 else 0)=(fun i => if i<a-h+1 then 1 else 0) := by
      funext i;split <;> split <;> omega
    rw [eq,prefix_less];omega
  have countG : finSum G=hi-lo := by
    unfold finSum G
    rw [fin_to_prefix n (fun i => if lo<i ∧ i≤hi then 1 else 0),prefix_between]
    omega
  rw [countF,countG] at sumB
  change total newd+h*(hi-lo)*(a-h+1)≤total old at sumB
  have base : total old≤total (@pathDist n) := by
    have hh := totalShift old pathDist 0 (fun x y => by change min _ _≤_+0; omega)
    simpa using hh
  have cap := Nat.mul_le_mul wide.2.2.2.1 wide.2.2.2.2
  have cap2 := Nat.mul_le_mul_right h cap
  rw [show 32*(a-h+1)*(32*(hi-lo))*h=1024*(h*(hi-lo)*(a-h+1)) by
    change _=(32*32)*(h*(hi-lo)*(a-h+1));ac_rfl] at cap2
  change n*n*h ≤1024*((total (@pathDist n)-total newd)-(total (@pathDist n)-total old))
  omega

#print axioms shift_loss
#print axioms shift_bonus
end Shortcuts
