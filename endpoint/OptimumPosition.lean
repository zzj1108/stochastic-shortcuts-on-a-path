import EndpointSquare
set_option autoImplicit false
namespace Shortcuts

private theorem derivative_right (n k : Int) :
    pot n (k+1)-pot n k =
    3*((2*n-k)*(2*n-k)-2*(n*n))+9*k-6*n-2 := by
  rw [pot_step]
  have nine (x : Int) : 9*x=3*x+3*x+3*x := by omega
  rw [nine];intPoly
private theorem derivative_left (n k : Int) :
    pot n k-pot n (k-1) =
    3*((2*n-k)*(2*n-k)-2*(n*n))+3*k+6*n-8 := by
  have h:=derivative_right n (k-1)
  rw [show k-1+1=k by omega] at h
  have nine (x : Int) : 9*x=3*x+3*x+3*x := by omega
  simp only [nine] at h
  intPoly

-- The two rational brackets certify |(2-k/n)-sqrt(2)| <= 32/n and
-- |(1+2a/n)-sqrt(2)| <= 34/n for every optimal single shortcut.
theorem optimal_endpoint_limits {n : Nat} (q : Chord n) (hq : bestSingle q) (hn : 512≤n) :
    let x := 2*(n : Int)-(span q : Int)
    let y := (n : Int)+2*q.1.val
    0≤x-32 ∧ (x-32)*(x-32)≤2*((n : Int)*n) ∧ 2*((n : Int)*n)≤(x+32)*(x+32) ∧
    0≤y-34 ∧ (y-34)*(y-34)≤2*((n : Int)*n) ∧ 2*((n : Int)*n)≤(y+34)*(y+34) := by
  let k:=span q;let x:=2*(n : Int)-(k : Int);let y:=(n : Int)+2*q.1.val
  have inte:=best_interior q hq hn
  change n≤8*k ∧ n≤8*(n-1-k) at inte
  have pen:=penalty_nonneg q hq.1
  have low: 24*(chordGain q : Int)≤pot n k+2*n := by
    have h:=(pot_bounds q hq.1).2;change _≤pot n k+2*n at h;omega
  have hi:=pot_best q hq (k+1) (by omega) (by omega)
  have lo:=pot_best q hq (k-1) (by omega) (by omega)
  rw [Int.natCast_succ] at hi
  rw [show ((k-1 : Nat) : Int)=(k : Int)-1 by omega] at lo
  have r:=derivative_right n k;have l:=derivative_left n k
  change _=3*(x*x-2*((n : Int)*n))+_ - _ -_ at r
  change _=3*(x*x-2*((n : Int)*n))+_+_ -_ at l
  have residual : -20*(n : Int)≤x*x-2*((n : Int)*n) ∧ x*x-2*((n : Int)*n)≤20*(n : Int) := by omega
  have far : (n : Int)≤x := by dsimp [x];omega
  have down : (x-32)*(x-32)=x*x-64*x+1024 := by
    simp only [Int.sub_mul,Int.mul_sub];rw [Int.mul_comm x 32];omega
  have up : (x+32)*(x+32)=x*x+64*x+1024 := by
    simp only [Int.add_mul,Int.mul_add];rw [Int.mul_comm x 32];omega
  have xl : 0≤x-32 ∧ (x-32)*(x-32)≤2*((n : Int)*n) ∧ 2*((n : Int)*n)≤(x+32)*(x+32) := by omega
  have bal:=best_balanced q hq
  have leg:=hq.1;have bound:=q.2.isLt
  have close : x-2≤y ∧ y≤x+2 := by dsimp [y,x,k,span,imbalance,tailR,legalSingle] at *;omega
  have yl : 0≤y-34 := by omega
  have a:=Int.mul_le_mul_of_nonneg_left (by omega : y-34≤x-32) yl
  have b:=Int.mul_le_mul_of_nonneg_right (by omega : y-34≤x-32) xl.1
  have c:=Int.mul_le_mul_of_nonneg_left (by omega : x+32≤y+34) (by omega : 0≤x+32)
  have d:=Int.mul_le_mul_of_nonneg_right (by omega : x+32≤y+34) (by omega : 0≤y+34)
  change 0≤x-32 ∧ _ ∧ _ ∧ 0≤y-34 ∧ _ ∧ _
  exact ⟨xl.1,xl.2.1,xl.2.2,yl,Int.le_trans (Int.le_trans a b) xl.2.1,Int.le_trans xl.2.2 (Int.le_trans c d)⟩

#print axioms optimal_endpoint_limits
end Shortcuts

