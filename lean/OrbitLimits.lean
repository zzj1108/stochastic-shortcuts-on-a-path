import OrbitBounds
import RankGeometry
set_option autoImplicit false
namespace Shortcuts
private theorem brackets (z w : Int) (h : z*z-2*(w*w) = -1 ∨ z*z-2*(w*w) = -9)
    (positive : 5≤w ∧ 4*w≤3*z) :
    z*z≤2*(w*w) ∧ 2*(w*w)≤(z+1)*(z+1) ∧
    (z+2*w+1)*(z+2*w+1)≤2*((z+w+2)*(z+w+2)) ∧
    2*((z+w+2)*(z+w+2))≤(z+2*w+1+4)*(z+2*w+1+4) := by
  constructor
  · omega
  constructor
  · simp only [Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul];omega
  constructor <;> intPoly

/-- Rational brackets of width 1/w and 4/n simultaneously certify the ratios
z/w, l/n, and m/n of the two infinite station-count sequences. -/
theorem pell_proportions (seed : Int × Int) (seed_ok : seed=(7,5) ∨ seed=(21,15)) (i : Nat) :
    let s:=Pell.orbit seed i
    let z:=s.1;let w:=s.2
    let n:=Pell.size s;let l:=Pell.leftTail s;let m:=Pell.halfSpan s
    (i : Int)<w ∧ 0<z ∧ z*z≤2*(w*w) ∧ 2*(w*w)≤(z+1)*(z+1) ∧
    (i : Int)<n ∧ 0<n+2*l ∧ (n+2*l)*(n+2*l)≤2*(n*n) ∧
    2*(n*n)≤(n+2*l+4)*(n+2*l+4) ∧ 2*(n-m)=n+2*l+2 := by
  dsimp only
  let s:=Pell.orbit seed i;let z:=s.1;let w:=s.2
  have seeds : 0<seed.1 ∧ 5≤seed.2 ∧ 4*seed.2≤3*seed.1 ∧ seed.1≤2*seed.2 ∧
      seed.1%2=1 ∧ seed.2%2=1 := by rcases seed_ok with rfl|rfl <;> decide
  have co:=Pell.cone seeds.1 (by omega : 0<seed.2) seeds.2.2.1 seeds.2.2.2.1 i
  change 4*w≤3*z ∧ z≤2*w ∧ seed.2+2*(i : Int)≤w at co
  have norm : z*z-2*(w*w) = -1 ∨ z*z-2*(w*w) = -9 := by
    rcases seed_ok with rfl|rfl
    · exact Or.inl (Pell.slow_norm i)
    · exact Or.inr (Pell.fast_norm i)
  have bs:=brackets z w norm ⟨by omega,co.1⟩
  have pr:=Pell.odd_orbit seed seeds.2.2.2.2.1 seeds.2.2.2.2.2 i
  change z%2=1 ∧ w%2=1 at pr
  change (i : Int)<w ∧ 0<z ∧ _ ∧ _ ∧ (i : Int)<z+w+2 ∧
    0<z+w+2+2*((w-1)/2) ∧ _ ∧ _ ∧ _
  have left : z+w+2+2*((w-1)/2)=z+2*w+1 := by omega
  refine ⟨by omega,by omega,bs.1,bs.2.1,by omega,by omega,?_,?_,?_⟩
  · change (z+w+2+2*((w-1)/2))*(z+w+2+2*((w-1)/2))≤_;rw [left];exact bs.2.2.1
  · change _≤(z+w+2+2*((w-1)/2)+4)*(z+w+2+2*((w-1)/2)+4);rw [left];exact bs.2.2.2
  · change 2*(z+w+2-(z+1)/2)=z+w+2+2*((w-1)/2)+2;omega

theorem first_sizes : (List.range 3).map (fun i=>Pell.size (Pell.orbit (7,5) i))=[14,72,410] ∧
    (List.range 3).map (fun i=>Pell.size (Pell.orbit (21,15) i))=[38,212,1226] := by decide
#print axioms pell_proportions
#print axioms first_sizes
end Shortcuts
