import EndpointBound
set_option autoImplicit false
namespace Shortcuts
theorem quadratic_location {n : Nat} (q e : Chord n) (hq : bestSingle q)
    (he : legalSingle e) (hn : 512≤n) :
    n*(moveCost e q*moveCost e q) ≤ 21000000*((chordGain q-chordGain e)+n) := by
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
  have bound := midpoint_square q e hq he
  change 3*(n : Int)*((h : Int)*h) + 6*((k : Int)-1)*imbalance e*imbalance e ≤ 24*((chordGain q : Int)-chordGain e)+40*(n : Int) at bound
  have castLoss : (loss : Int)=(chordGain q : Int)-chordGain e := by dsimp [loss];omega
  have castLen : ((k-1 : Nat) : Int)=(k : Int)-1 := by omega
  have plus : 3*n*(h*h) + 6*(k-1)*u*u ≤ 24*loss+40*n := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul,castLoss,castLen]
    rcases im with hi|hi <;> rw [hi] at bound
    · exact bound
    · simpa only [Int.mul_neg,Int.neg_mul,Int.neg_neg] using bound
  have balance := best_balanced q hq
  have dist : D≤δ+u+1 := by
    have x := q.2.isLt;have ql := hq.1
    dsimp [D,δ,k,v,moveCost,pathDist,u,a,r,imbalance,span,tailR,legalSingle] at *;omega
  have dd : δ≤2*h+1 := by dsimp [h];omega
  have normalized : 3*(n*(h*h))+6*((k-1)*(u*u))≤24*loss+40*n := by
    rw [show 3*(n*(h*h))=3*n*(h*h) by ac_rfl,show 6*((k-1)*(u*u))=6*(k-1)*u*u by ac_rfl];exact plus
  have reduce (x : Nat) (small : D≤128*x) (cap : n*(x*x)≤32*(24*loss+40*n)) :
      n*(D*D)≤21000000*(loss+n) := by
    have a:=Nat.mul_le_mul_left n (Nat.mul_le_mul small small)
    rw [show n*(128*x*(128*x))=16384*(n*(x*x)) by change _=(128*128)*_;ac_rfl] at a
    omega
  change n*(D*D)≤21000000*(loss+n)
  by_cases wide : n≤32*(k-1)
  · have b:=Nat.mul_le_mul_right (u*u) wide
    rw [show 32*(k-1)*(u*u)=32*((k-1)*(u*u)) by ac_rfl] at b
    by_cases first : D≤128*h
    · apply reduce h first;omega
    by_cases second : D≤128*u
    · apply reduce u second;omega
    apply reduce 1 (by omega);simp;omega
  · have ds : u≤32*δ := by dsimp [δ];omega
    by_cases x : D≤128*h
    · apply reduce h x;omega
    apply reduce 1 (by omega);simp;omega

#print axioms quadratic_location
end Shortcuts

