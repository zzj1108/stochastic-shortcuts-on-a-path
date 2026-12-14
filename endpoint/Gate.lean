import LawReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace PathLaw
def qf : Key := ⟨-1,1,1,1⟩
def re : Key := ⟨3,1,1,1⟩
def energy (p : ℤ) (z : Key) :=
  5*(z.m^2+z.a^2+2*penalty p z+min 0 (4-4*z.m))+4*(z.b^2+z.c^2)

private theorem shortTable : ∀ p : Fin 2, ∀ m : Fin 7, ∀ a b c : Fin 3,
    let z : Key := ⟨(m.val:ℤ)-2,a.val,b.val,c.val⟩
    ok z → energy p.val z < 30 →
      z=qe ∨ z=qf ∨ z=re ∨ ((p.val:ℤ)=0 ∧ z=ee) ∨ ((p.val:ℤ)=1 ∧ z=qr) := by
  decide +kernel

theorem smallEnergy {p : ℤ} {z : Key} (hp : p=0 ∨ p=1) (hz : ok z)
    (h : energy p z < 30) :
    z=qe ∨ z=qf ∨ z=re ∨ (p=0 ∧ z=ee) ∨ (p=1 ∧ z=qr) := by
  have pn : 0≤penalty p z := by unfold penalty;split_ifs <;> decide
  have i := hz.1
  have j := hz.2.1
  have k := hz.2.2.1
  have b : 0≤z.m^2+min 0 (4-4*z.m) := by
    rw [min_def];split <;> nlinarith [sq_nonneg (z.m-2)]
  have aa : z.a<3 := by unfold energy at h;by_contra!;nlinarith [sq_nonneg z.b,sq_nonneg z.c]
  have bb : z.b<3 := by unfold energy at h;by_contra!;nlinarith [sq_nonneg z.a,sq_nonneg z.c]
  have cc : z.c<3 := by unfold energy at h;by_contra!;nlinarith [sq_nonneg z.a,sq_nonneg z.b]
  have mm : -2≤z.m ∧ z.m≤4 := by
    have hm : z.m^2+min 0 (4-4*z.m)<6 := by
      unfold energy at h;nlinarith [sq_nonneg z.a,sq_nonneg z.b,sq_nonneg z.c]
    rw [min_def] at hm
    constructor
    · by_contra! x;have : z.m≤ -3 := by omega
      split at hm <;> nlinarith
    · by_contra! x;have : 5≤z.m := by omega
      split at hm <;> nlinarith
  have t := shortTable ⟨p.toNat,by omega⟩ ⟨(z.m+2).toNat,by omega⟩
      ⟨z.a.toNat,by omega⟩ ⟨z.b.toNat,by omega⟩ ⟨z.c.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg i, Int.toNat_of_nonneg j, Int.toNat_of_nonneg k,
    Int.toNat_of_nonneg (show 0≤p by omega), Int.toNat_of_nonneg (show 0≤z.m+2 by omega),
    add_sub_cancel_right] at t
  exact t hz h

def contender (p : ℤ) (t : ℝ) (z : Key) : Prop :=
  U p z t ≤ U p qe t + 1/100 ∧ U p z t ≤ U p ee t + 1/100 ∧ U p z t ≤ U p qr t + 1/100

theorem keyGate {p : ℤ} {t : ℝ} {z : Key} (hp : p=0 ∨ p=1) (ht : 0≤t ∧ t≤2)
    (hz : ok z) (c : contender p t z) :
    z=qe ∨ (z=qf ∧ t≤1/100) ∨ (p=0 ∧ z=ee ∧ 1/2≤t) ∨ (p=1 ∧ z=qr ∧ 1/2≤t) := by
  have rr : R<29/20 := by nlinarith [rsq,rb.1]
  have x := c.1
  rw [show U p qe t=4*R-2*t by norm_num [U,qe,penalty,D];ring] at x
  have m : (min 0 (4-4*(z.m:ℝ)))≤2*t-2*(z.m:ℝ)*t := by
    rcases le_total (z.m:ℝ) 1 with u|u
    · exact (min_le_left ..).trans (by nlinarith [ht.1])
    · exact (min_le_right ..).trans (by nlinarith [ht.2])
  have y := mul_le_mul_of_nonneg_right (show 4/5≤D by unfold D;linarith [rb.1])
    (show 0≤(z.b:ℝ)^2+(z.c:ℝ)^2 by positivity)
  have e : (energy p z:ℝ)<30 := by
    unfold energy;push_cast
    unfold U at x;linarith only [x,m,y,rr]
  rcases smallEnergy hp hz (by exact_mod_cast e) with h|h|h|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    rw [h] at x;norm_num [U,qf,penalty,D] at x;linarith
  · exfalso
    rw [h] at c
    rcases hp with rfl|rfl <;> norm_num [contender,U,re,ee,qr,qe,penalty,D] at c <;>
      linarith [ht.2,rb.1,rb.2]
  · refine Or.inr (Or.inr (Or.inl ⟨rfl,h,?_⟩))
    rw [h] at x;norm_num [U,ee,penalty,D] at x;linarith [rb.1]
  · refine Or.inr (Or.inr (Or.inr ⟨rfl,h,?_⟩))
    rw [h] at x;norm_num [U,qr,penalty,D] at x;linarith [rb.2]

#print axioms keyGate
end PathLaw
