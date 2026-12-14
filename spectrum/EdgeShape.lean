import RankGeometry
set_option autoImplicit false
namespace Shortcuts

def spread (t a ε : Nat) := (t-a)+(a-(t+ε))

theorem balance_product_for_center (a r t ε : Nat) (h : a+r=2*t+ε) (he : ε≤1) :
    a*r + spread t a ε*(spread t a ε+ε) = t*(t+ε) := by
  by_cases hlo : a<t
  · let h := t-a
    have h₁ : t=a+h := by dsimp [h];omega
    have h₂ : r=a+h+h+ε := by dsimp [h];omega
    have h₃ : spread t a ε=h := by dsimp [spread,h];omega
    rw [h₃,h₁,h₂]; natPoly
  · by_cases hhi : t+ε<a
    · let h := a-(t+ε)
      have h₁ : t=r+h := by dsimp [h];omega
      have h₂ : a=r+h+h+ε := by dsimp [h];omega
      have h₃ : spread t a ε=h := by dsimp [spread,h];omega
      rw [h₃,h₁,h₂]; natPoly
    · have h₃ : spread t a ε=0 := by unfold spread;omega
      rw [h₃]; simp only [Nat.zero_mul,Nat.add_zero]
      obtain h₁|h₂ : a=t ∨ r=t := by omega
      · rw [h₁,show r=t+ε by omega]
      · rw [h₂,show a=t+ε by omega,Nat.mul_comm]

theorem shape_score {n : Nat} (a b : Fin n) (ev : Bool) (s j : Nat)
    (hn : n=2*(s+1)) (hs : j≤s) (hj : 1≤j)
    (hk : b.val=a.val+2*j+(if ev then 0 else 1)) :
    let t := s-j
    let ε := if ev then 1 else 0
    let h := spread t a.val ε
    let k := b.val-a.val
    6*((singleGain a b : Nat) : Int)+6*((k-1)*h*(h+ε) : Nat) = rowScore ev s j := by
  let t := s-j
  let r := n-1-b.val
  have hb := b.isLt
  have sep : a.val≤b.val := by cases ev <;> simp_all <;> omega
  have castT : (s : Int)-(j : Int)=(t : Int) := by dsimp [t];omega
  rw [singleGain_formula a b sep]
  dsimp only
  cases ev with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,rowScore,castT] at *
    have k : b.val-a.val=2*j+1 := by omega
    have tails : a.val+r=2*t+0 := by dsimp [t,r];omega
    have bp := balance_product_for_center a.val r t 0 tails (by decide)
    have H := inner_odd j
    rw [k,wings_odd]
    change 6*(((a.val*r*(2*j+1-1)+(a.val+r)*(j*(j+1))+interior (2*j+1) : Nat)) : Int) +
      6*(((2*j+1-1)*spread t a.val 0*(spread t a.val 0+0) : Nat) : Int) = oddScore t j
    rw [tails]; simp only [Nat.add_zero,Nat.add_sub_cancel] at *
    have mult := congrArg (fun x => x*(2*j)) bp
    have eq : 6*(a.val*r*(2*j)+(2*t)*(j*(j+1))+interior (2*j+1))+
        6*(2*j*spread t a.val 0*spread t a.val 0) =
        6*(t*t*(2*j)+(2*t)*(j*(j+1)))+2*(j*(j+1)*(j+2)) := by
      simp only [Nat.add_mul] at mult
      rw [show 2*j*spread t a.val 0*spread t a.val 0 =
        spread t a.val 0*spread t a.val 0*(2*j) by ac_rfl]
      omega
    have ic := congrArg (fun v : Nat => (v : Int)) eq
    unfold oddScore; intPoly
  | true =>
    simp only [↓reduceIte,rowScore,castT,Nat.add_zero] at *
    have k : b.val-a.val=2*j := by omega
    have tails : a.val+r=2*t+1 := by dsimp [t,r];omega
    have bp := balance_product_for_center a.val r t 1 tails (by decide)
    have H := inner_even j
    rw [k,wings_even]
    change 6*(((a.val*r*(2*j-1)+(a.val+r)*(j*j)+interior (2*j) : Nat)) : Int) +
      6*(((2*j-1)*spread t a.val 1*(spread t a.val 1+1) : Nat) : Int) = evenScore t j
    rw [tails]
    have mult := congrArg (fun x => x*(2*j-1)) bp
    have eq : 6*(a.val*r*(2*j-1)+(2*t+1)*(j*j)+interior (2*j))+
      6*((2*j-1)*spread t a.val 1*(spread t a.val 1+1)) =
      6*(t*(t+1)*(2*j-1)+(2*t+1)*(j*j))+j*(j+1)*(2*j+1) := by
      simp only [Nat.add_mul] at mult
      rw [show (2*j-1)*spread t a.val 1*(spread t a.val 1+1) =
        (spread t a.val 1*(spread t a.val 1+1))*(2*j-1) by ac_rfl]
      omega
    have ic := congrArg (fun v : Nat => (v : Int)) eq
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at ic
    have sub : ((2*j-1 : Nat) : Int)=2*(j : Int)-1 := by omega
    rw [sub] at ic
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one,sub]
    unfold evenScore; intPoly

#print axioms shape_score
end Shortcuts
