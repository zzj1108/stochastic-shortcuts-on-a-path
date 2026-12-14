import Localization
set_option autoImplicit false
namespace Shortcuts

theorem uniform_edge_location {n : Nat} (q e : Chord n) (hq : bestSingle q)
    (he : legalSingle e) (hn : 512≤n) :
    n*moveCost e q ≤ 2000*((chordGain q-chordGain e)+n) := by
  let k := span e; let v := span q
  let δ := (k-v)+(v-k)
  let h := δ/2
  let a := e.1.val; let r := tailR e
  let u := (a-r)+(r-a)
  let loss := chordGain q-chordGain e
  let D := moveCost e q
  have interior := (best_interior q hq hn).1
  change n≤8*v at interior
  have kl : 2≤k := by dsimp [k,span,legalSingle] at *;omega
  have sl : chordGain e≤chordGain q := hq.2 e he
  have ab := e.1.isLt;have bb := e.2.isLt
  have un : u≤n := by dsimp [u,a,r,tailR];omega
  have im : imbalance e=(u : Int) ∨ imbalance e= -(u : Int) := by
    dsimp only [u,a,r,imbalance];omega
  have bound := midpoint_bound q e hq he
  change 3*(n : Int)*h + 6*((k : Int)-1)*imbalance e*imbalance e ≤ 24*((chordGain q : Int)-chordGain e)+40*(n : Int) at bound
  have castLoss : (loss : Int)=(chordGain q : Int)-chordGain e := by dsimp [loss];omega
  have castLen : ((k-1 : Nat) : Int)=(k : Int)-1 := by omega
  have plus : 3*n*h + 6*(k-1)*u*u ≤ 24*loss+40*n := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul,castLoss,castLen]
    rcases im with hi|hi <;> rw [hi] at bound
    · exact bound
    · simpa only [Int.mul_neg,Int.neg_mul,Int.neg_neg] using bound
  have dur : n*δ≤24*loss+41*n := by
    have z := Nat.mul_le_mul_left n (by dsimp [h];omega : δ≤2*h+1)
    rw [show n*(2*h+1)=2*(n*h)+n by rw [Nat.mul_add,Nat.mul_one];ac_rfl] at z
    rw [show 3*n*h=3*(n*h) by ac_rfl] at plus
    omega
  have balance := best_balanced q hq
  have dist : D≤δ+u+1 := by
    have x := q.2.isLt;have ql := hq.1
    dsimp [D,δ,k,v,moveCost,pathDist,u,a,r,imbalance,span,tailR,legalSingle] at *;omega
  have lb : n*u≤ 32*(24*loss+41*n) := by
    by_cases wide : n≤32*(k-1)
    · by_cases zero : u=0
      · simp [zero]
      · have z := Nat.mul_le_mul_right u wide
        have z₂ := Nat.mul_le_mul_left ((k-1)*u) (by omega : 1≤u)
        simp only [Nat.mul_one] at z₂
        rw [show 32*(k-1)*u=32*((k-1)*u) by ac_rfl] at z
        rw [show 6*(k-1)*u*u=6*((k-1)*u*u) by ac_rfl] at plus
        omega
    · have ds : u≤32*δ := by dsimp [δ];omega
      have z := Nat.mul_le_mul_left n ds
      rw [show n*(32*δ)=32*(n*δ) by ac_rfl] at z
      omega
  have result := Nat.mul_le_mul_left n dist
  simp only [Nat.mul_add,Nat.mul_one] at result
  change n*D≤2000*(loss+n);omega

#print axioms uniform_edge_location
end Shortcuts
