import Numerics
set_option autoImplicit false
namespace Pell

theorem cone {s : Int × Int} (hz : 0<s.1) (hw : 0<s.2)
    (ha : 4*s.2≤3*s.1) (hb : s.1≤2*s.2) (i : Nat) :
    let u := orbit s i
    4*u.2≤3*u.1 ∧ u.1≤2*u.2 ∧ s.2+2*(i : Int)≤u.2 := by
  induction i with
  | zero => simpa [orbit] using And.intro ha hb
  | succ k ih =>
    have pos := positive_orbit s hz hw k
    change 4*(orbit s k).2≤3*(orbit s k).1 ∧ _ ∧ _ at ih
    simp only [orbit,step,Int.natCast_succ]
    omega

theorem orbit_large (seed : Int × Int) (hs : seed=(7,5) ∨ seed=(21,15)) (i : Nat) (hi : 200000≤i) :
    let u := orbit seed i
    let l := (leftTail u).toNat
    let m := (halfSpan u).toNat
    let n := 2*(l+m+1)
    200000≤l ∧ 3≤m ∧ 2≤min l m-2 ∧ n≤16*(min l m-2) ∧
    m>l+1 ∧ 6000*n<(l+1)*(m-l-1) ∧ n≤8*(l+1) ∧ n≤8*m ∧ n≤8*l ∧
    n≤32*(m-l-1) := by
  let u := orbit seed i
  have seedok : 0<seed.1 ∧ 0<seed.2 ∧ 4*seed.2≤3*seed.1 ∧ seed.1≤2*seed.2 := by
    rcases hs with rfl|rfl <;> decide
  obtain ⟨ca,cb,grow⟩ := cone seedok.1 seedok.2.1 seedok.2.2.1 seedok.2.2.2 i
  have pos := positive_orbit seed seedok.1 seedok.2.1 i
  have base : 5≤seed.2 := by rcases hs with rfl|rfl <;> decide
  change 4*u.2≤3*u.1 at ca;change u.1≤2*u.2 at cb;change seed.2+2*(i : Int)≤u.2 at grow
  change 0<u.1 ∧ 0<u.2 at pos
  let l := (leftTail u).toNat; let m := (halfSpan u).toNat
  have lin : 200000≤l ∧ 3≤m ∧ l+1<m ∧ 48001≤m-l-1 ∧
      2*(l+m+1)≤16*(min l m-2) ∧ 2*(l+m+1)≤8*(l+1) ∧
      2*(l+m+1)≤8*m ∧ 2*(l+m+1)≤8*l ∧ 2*(l+m+1)≤32*(m-l-1) := by
    dsimp only [l,m,leftTail,halfSpan]
    omega
  have mul := Nat.mul_le_mul_left (l+1) lin.2.2.2.1
  change 200000≤l ∧ 3≤m ∧ 2≤min l m-2 ∧ 2*(l+m+1)≤16*(min l m-2) ∧
    m>l+1 ∧ 6000*(2*(l+m+1))<(l+1)*(m-l-1) ∧ 2*(l+m+1)≤8*(l+1) ∧
    2*(l+m+1)≤8*m ∧ 2*(l+m+1)≤8*l ∧ 2*(l+m+1)≤32*(m-l-1)
  omega

#print axioms orbit_large
end Pell
