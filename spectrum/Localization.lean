import Potential
set_option autoImplicit false
namespace Shortcuts

theorem penalty_nonneg {n : Nat} (e : Chord n) (h : legalSingle e) :
    0≤6*((span e : Int)-1)*imbalance e*imbalance e := by
  have k : 2≤span e := by dsimp [span,legalSingle] at *;omega
  have sq : 0≤imbalance e*imbalance e := by
    by_cases p : 0≤imbalance e
    · exact Int.mul_nonneg p p
    · have po : 0≤ -imbalance e := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg po po
  have nn := Int.mul_nonneg (by omega : 0≤6*((span e : Int)-1)) sq
  simpa only [Int.mul_assoc] using nn

theorem best_interior {n : Nat} (q : Chord n) (hq : bestSingle q) (hn : 512≤n) :
    n≤8*span q ∧ n≤8*(n-1-span q) := by
  let k := span q; let M := chordGain q
  have k2 : 2≤k := by have := hq.1; dsimp [legalSingle,k,span] at *;omega
  have kn : k<n := by dsimp [k,span];have := q.2.isLt;omega
  have pen := penalty_nonneg q hq.1
  have low := (pot_bounds q hq.1).2
  change 24*(M : Int)+_≤pot n k+2*n at low
  have low' : 24*(M : Int)≤pot n k+2*n := by omega
  constructor
  · by_cases ok : n≤8*k; exact ok
    have upper := pot_best q hq (k+1) (by omega) (by omega)
    have step := pot_step n k
    rw [Int.natCast_succ] at upper
    have mult := Int.mul_le_mul_of_nonneg_left (by omega : 4*(k : Int)≤n) (by omega : 0≤(n : Int))
    have nsq := Int.mul_le_mul_of_nonneg_left (by omega : (16 : Int)≤n) (by omega : 0≤(n : Int))
    have sq := Int.mul_nonneg (by omega : 0≤(k : Int)) (by omega : 0≤(k : Int))
    change 24*(M : Int)+18*n≥_ at upper
    have ex : (3-4*(n : Int))*k=3*(k : Int)-(n : Int)*(4*(k : Int)) := by intPoly
    rw [ex,Int.mul_assoc 2] at step
    omega
  · by_cases ok : n≤8*(n-1-k);exact ok
    let i := k-1
    have ik : i+1=k := by dsimp [i];omega
    have upper := pot_best q hq i (by omega) (by omega)
    change pot n i≤24*(M : Int)+18*n at upper
    have step := pot_step n i
    rw [show (i : Int)+1=(k : Int) by omega] at step
    have enough : 2*(n : Int)+16≤3*(i : Int) := by omega
    have mult := Int.mul_le_mul_of_nonneg_left enough (by omega : 0≤(n : Int))
    have sq := Int.mul_le_mul_of_nonneg_right (by omega : (i : Int)≤n) (by omega : 0≤(i : Int))
    have eq : (n : Int)*(2*n+16)=2*((n : Int)*n)+16*(n : Int) := by
      rw [Int.mul_add];congr 1 <;> ac_rfl
    rw [eq,show (n : Int)*(3*(i : Int))=3*((n : Int)*i) by ac_rfl] at mult
    rw [show (3-4*(n : Int))*i=3*(i : Int)-4*((n : Int)*i) by intPoly,Int.mul_assoc 2] at step
    omega

-- Discrete midpoint concavity: constants are kept explicit to avoid limits in
-- the subsequent comparison of all candidate placements.
theorem midpoint_square {n : Nat} (q e : Chord n) (hq : bestSingle q) (he : legalSingle e) :
    let M := chordGain q; let G := chordGain e
    let k := span e; let v := span q
    let d := (k-v)+(v-k); let h := d/2
    3*(n : Int)*((h : Int)*h) + 6*((k : Int)-1)*imbalance e*imbalance e ≤
      24*((M : Int)-G)+40*(n : Int) := by
  let k := span e; let v := span q
  let a := min k v; let b := max k v;let h := (b-a)/2
  have legalQ := hq.1
  have ranges : 2≤a ∧ a≤b ∧ b<n := by
    have x := e.2.isLt; have y := q.2.isLt
    dsimp [legalSingle] at he legalQ;dsimp [a,b,k,v,span];omega
  have z₁ := pot_best q hq (a+h) (by dsimp [h];omega) (by dsimp [h];omega)
  have z₂ := pot_best q hq (b-h) (by dsimp [h];omega) (by dsimp [h];omega)
  have mid := pot_mid n a b h
  have hc : ((b-h : Nat) : Int)=(b : Int)-h := by dsimp [h];omega
  rw [Int.natCast_add] at z₁;rw [hc] at z₂
  have pref := (pot_bounds q hq.1).2
  have pos := penalty_nonneg q hq.1
  have qlow : 24*(chordGain q : Int)≤pot n v+2*n := by change _≤pot n v+2*n at pref;omega
  have elow := (pot_bounds e he).2
  change 24*(chordGain e : Int)+6*((k : Int)-1)*imbalance e*imbalance e≤pot n k+2*n at elow
  have large : 0≤4*(n : Int)-2-(a : Int)-b ∧ (n : Int)≤4*(n : Int)-2-(a : Int)-b := by omega
  have geom : 3*(n : Int)*((h : Int)*h) ≤ 3*(h : Int)*((b : Int)-a-h)*(4*(n : Int)-2-a-b) := by
    have ih : (h : Int)≤(b : Int)-a-h := by dsimp [h] at *;omega
    have m₁ := Int.mul_le_mul_of_nonneg_left ih (by omega : 0≤(h : Int))
    have m₂ := Int.mul_le_mul_of_nonneg_right m₁ large.1
    have hh0 := Int.mul_nonneg (by omega : 0≤(h : Int)) (by omega : 0≤(h : Int))
    have m₃ := Int.mul_le_mul_of_nonneg_left large.2 hh0
    rw [show 3*(n : Int)*((h : Int)*h)=3*(((h : Int)*h)*n) by ac_rfl,
        show 3*(h : Int)*((b : Int)-a-h)*(4*(n : Int)-2-a-b)=
          3*((h*((b : Int)-a-h))*(4*(n : Int)-2-a-b)) by ac_rfl]
    omega
  have sum : pot n a+pot n b = pot n k+pot n v := by
    dsimp [a,b];by_cases kv : k≤v
    · rw [Nat.min_eq_left kv,Nat.max_eq_right kv]
    · have vk : v≤k := by omega
      rw [Nat.min_eq_right vk,Nat.max_eq_left vk,Int.add_comm]
  have hh : ((k-v)+(v-k))/2=h := by dsimp [a,b,h];omega
  change 3*(n : Int)*(((((k-v)+(v-k))/2 : Nat) : Int)*((((k-v)+(v-k))/2 : Nat) : Int))+_≤_
  rw [hh]
  change 3*(n : Int)*((h : Int)*h)+6*((k : Int)-1)*imbalance e*imbalance e≤24*((chordGain q : Int)-chordGain e)+40*(n : Int)
  omega

theorem midpoint_bound {n : Nat} (q e : Chord n) (hq : bestSingle q) (he : legalSingle e) :
    let M := chordGain q; let G := chordGain e
    let k := span e; let v := span q
    let d := (k-v)+(v-k); let h := d/2
    3*(n : Int)*(h : Int) + 6*((k : Int)-1)*imbalance e*imbalance e ≤
      24*((M : Int)-G)+40*(n : Int) := by
  let d := (span e-span q)+(span q-span e);let h:=d/2
  have z:=midpoint_square q e hq he
  change 3*(n : Int)*((h : Int)*h)+_≤_ at z
  change 3*(n : Int)*h+_≤_
  have sq : (h : Int)≤(h : Int)*h := by
    by_cases zero : h=0
    · simp [zero]
    · have v:=Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int)≤h) (by omega : 0≤(h : Int))
      simpa using v
  have v:=Int.mul_le_mul_of_nonneg_left sq (by omega : 0≤3*(n : Int))
  omega

#print axioms midpoint_bound
end Shortcuts
