import GlobalMargin
set_option autoImplicit false
namespace Shortcuts

def pot (n k : Int) :=
  let t := n-1-k
  6*(k-1)*t*t+6*t*k*k+k*k*k+3*k*k

theorem pot_mid (n a b h : Int) :
    pot n (a+h)+pot n (b-h)-pot n a-pot n b =
      3*h*(b-a-h)*(4*n-2-a-b) := by unfold pot;intPoly

theorem pot_step (n k : Int) :
    pot n (k+1)-pot n k=3*(k*k+(3-4*n)*k+2*n*n-2*n)-2 := by
  unfold pot;intPoly

-- Exact bounded rounding corrections, expressed using the parity of k.
private theorem correction {n : Nat} (a b : Fin n) (hj : a.val+1<b.val) :
    let k := b.val-a.val
    let r := n-1-b.val
    let u : Int := (a.val : Int)-(r : Int)
    let z := 24*(singleGain a b : Int)+6*((k : Int)-1)*u*u-pot n k
    (-(12*(n : Int))) ≤ z ∧ z≤2*(n : Int) := by
  let k := b.val-a.val; let r := n-1-b.val; let j := k/2
  have sb := b.isLt
  have hk : 2≤k := by dsimp [k];omega
  have tail : (n : Int)-1-(k : Int) = (a.val : Int)+(r : Int) := by dsimp [k,r];omega
  have sub : ((k-1 : Nat) : Int)=(k : Int)-1 := by omega
  have jpos : 0<j := by dsimp [j];omega
  have sg := singleGain_formula a b (by change a.val≤b.val;omega)
  change singleGain a b=a.val*r*(k-1)+(a.val+r)*wing k+interior k at sg
  have ic := congrArg (fun z : Nat => (z : Int)) sg
  simp only [Int.natCast_add,Int.natCast_mul,sub] at ic
  dsimp only
  change -(12*(n : Int))≤24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-pot n k ∧ _
  change _ ∧ 24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-pot n k≤2*(n : Int)
  unfold pot;rw [tail]
  by_cases parity : k%2=0
  · have kj : k=2*j := by dsimp [j];omega
    have eh := congrArg (fun z : Nat => (z : Int)) (inner_even j)
    rw [kj,wings_even] at ic
    have exactEq : 24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-
        (6*((k : Int)-1)*(a.val+r)*(a.val+r)+6*(a.val+r)*k*k+(k : Int)*k*k+3*(k : Int)*k)=2*k := by
      rw [kj];intPoly
    rw [exactEq]; dsimp [k];omega
  · have kj : k=2*j+1 := by dsimp [j];omega
    have oh := congrArg (fun z : Nat => (z : Int)) (inner_odd j)
    rw [kj,wings_odd] at ic
    have exactEq : 24*(singleGain a b : Int)+6*((k : Int)-1)*((a.val : Int)-r)*((a.val : Int)-r)-
        (6*((k : Int)-1)*(a.val+r)*(a.val+r)+6*(a.val+r)*k*k+(k : Int)*k*k+3*(k : Int)*k)=
        -6*((a.val : Int)+r)-(k : Int)-3 := by
      rw [kj];intPoly
    rw [exactEq]; dsimp [k,r];omega

def span {n : Nat} (e : Chord n) := e.2.val-e.1.val
def tailR {n : Nat} (e : Chord n) := n-1-e.2.val
def imbalance {n : Nat} (e : Chord n) : Int := (e.1.val : Int)-(tailR e : Int)
def legalSingle {n : Nat} (e : Chord n) := e.1.val+1<e.2.val
def bestSingle {n : Nat} (q : Chord n) := legalSingle q ∧ ∀ e : Chord n, legalSingle e → chordGain e≤chordGain q

theorem pot_bounds {n : Nat} (e : Chord n) (he : legalSingle e) :
    let t := 24*(chordGain e : Int)+6*((span e : Int)-1)*imbalance e*imbalance e
    pot n (span e)-12*n ≤ t ∧ t≤pot n (span e)+2*n := by
  have z := correction e.1 e.2 he
  change -(12*(n : Int))≤24*(chordGain e : Int)+6*((span e : Int)-1)*imbalance e*imbalance e-pot n (span e) ∧
    24*(chordGain e : Int)+6*((span e : Int)-1)*imbalance e*imbalance e-pot n (span e)≤2*(n : Int) at z
  dsimp only;omega

def centered {n : Nat} (k : Nat) (hk : k<n) : Chord n :=
  (⟨(n-1-k)/2,by omega⟩,⟨(n-1-k)/2+k,by omega⟩)

theorem pot_best {n : Nat} (q : Chord n) (hq : bestSingle q) (k : Nat) (h₂ : 2≤k) (hk : k<n) :
    pot n k≤24*(chordGain q : Int)+18*n := by
  let e := centered k hk
  have v : legalSingle e := by dsimp [e,centered,legalSingle];omega
  have len : span e=k := by dsimp [span,e,centered];omega
  have bal : imbalance e=0 ∨ imbalance e= -1 := by dsimp [imbalance,tailR,e,centered];omega
  have z := (pot_bounds e v).1
  rw [len] at z
  have best := hq.2 e v
  rcases bal with h|h <;> rw [h] at z <;> simp at z <;> omega

theorem best_balanced {n : Nat} (q : Chord n) (hq : bestSingle q) :
    -1≤imbalance q ∧ imbalance q≤1 := by
  let k := span q; let r := tailR q; let a := q.1.val
  have hb := q.2.isLt; have ha : q.1.val+1<q.2.val := hq.1
  have hk : 2≤k := by dsimp [k,span];omega
  have hkn : k<n := by dsimp [k,span];omega
  let t := (n-1-k)/2; let ε := (n-1-k)%2
  have sum : a+r=2*t+ε := by dsimp [a,r,t,ε,k,tailR,span];omega
  have heps : ε≤1 := by dsimp [ε];omega
  have prod := balance_product_for_center a r t ε sum heps
  let e := centered k hkn
  have leg : legalSingle e := by dsimp [e,centered,legalSingle];omega
  have eq1 := singleGain_formula q.1 q.2 (by change q.1.val≤q.2.val;omega)
  change chordGain q=a*r*(k-1)+(a+r)*wing k+interior k at eq1
  have eq2 := singleGain_formula e.1 e.2 (by have := leg;change e.1.val≤e.2.val;unfold legalSingle at *;omega)
  have len : e.2.val-e.1.val=k := by dsimp [e,centered];omega
  have right : n-1-e.2.val=t+ε := by dsimp [e,centered,t,ε];omega
  dsimp only at eq2;rw [len,right] at eq2
  change chordGain e=t*(t+ε)*(k-1)+(t+(t+ε))*wing k+interior k at eq2
  rw [show t+(t+ε)=a+r by omega] at eq2
  have max := hq.2 e leg
  have hprod : t*(t+ε)≤a*r := by
    by_cases bad : a*r<t*(t+ε)
    · have strict := Nat.mul_lt_mul_of_pos_right bad (by omega : 0<k-1);omega
    · omega
  have hh : spread t a ε=0 := by
    by_cases pos : 0<spread t a ε
    · have p := Nat.mul_pos pos (by omega : 0<spread t a ε+ε);omega
    · omega
  change -1≤(a : Int)-r ∧ (a : Int)-r≤1
  unfold spread at hh;omega

#print axioms pot_bounds
end Shortcuts
