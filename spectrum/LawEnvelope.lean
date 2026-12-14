import LawInterval
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace PathLaw
private theorem step {r : Branch} {z y : Key} {t : ℝ} {k : ℝ}
    (v : Verified r t) (g : Good r y t) (s : slack r t≤2) (kp : 0≤k)
    (dg : G z-G y≤k) (du : 3*k+2≤U r.parity z t-U r.parity y t) : Good r z t := by
  have h := (mul_le_mul_of_nonneg_left dg v.coeff.1).trans (mul_le_mul_of_nonneg_right v.coeff.2 kp)
  obtain ⟨a,b,_⟩ := g
  unfold Good diff loss extra at *
  refine ⟨?_,?_,fun _ => ?_⟩ <;> linarith

private theorem mini {a b c d : ℝ} (h : a≤c+4) (g : b≤d+4) :
    max 0 (min a b - 2) ≤ max 0 (min c d - 2) + 4 := by
  have h₁ := min_le_left a b
  have h₂ := min_le_right a b
  have h₃ := le_max_right (0:ℝ) (min c d-2)
  have h₄ := le_max_left (0:ℝ) (min c d-2)
  apply max_le (by linarith)
  rcases min_choice c d with hh|hh <;> linarith

def measure (z : Key) := (z.m.natAbs+z.a.toNat+z.b.toNat+z.c.toNat)
theorem global {r : Branch} {t : ℝ} (hr : r∈table) (hl : L r≤t) (hu : t≤H r)
    (z : Key) (hz : ok z) : Good r z t := by
  have v := branch_valid hr hl hu
  have s : slack r t≤2 := by
    have t0 := v.phase.1
    have h := (branch_valid hr (le_refl (L r)) v.width.le).phase.1
    exact (min_le_left _ _).trans (by linarith [v.phase.2])
  have d0 : (4:ℝ)/5 < D := by unfold D; linarith [rb.1]
  have r0 : 0<R := by linarith [rb.1]
  induction z using ((_root_.measure measure).wf.induction) with
  | h z ih =>
    change ∀ w, measure w < measure z → ok w → Good r w t at ih
    by_cases ml : z.m < -2
    · let y : Key := ⟨z.m+4,z.a,z.b,z.c⟩
      have g := ih y (by dsimp [measure,y];omega) (by dsimp [ok,y] at *;omega)
      apply step (z:=z) v g s (k:=0) le_rfl (sub_nonpos.mpr le_rfl)
      have mp : (z.m:ℝ)≤ -3 := by exact_mod_cast (by omega : z.m≤ -3)
      have p : penalty r.parity y=penalty r.parity z := by
        unfold penalty; dsimp [y]; rw [show (z.m+4+z.a)%4=(z.m+z.a)%4 by omega]
      rw [U,U,p]
      dsimp [y];push_cast
      linarith only [mp,v.phase.1]
    by_cases mh : 4<z.m
    · let y : Key := ⟨z.m-4,z.a,z.b,z.c⟩
      have g := ih y (by dsimp [measure,y];omega) (by dsimp [ok,y] at *;omega)
      apply step (z:=z) v g s (k:=0) le_rfl (sub_nonpos.mpr le_rfl)
      have mp : 5≤(z.m:ℝ) := by exact_mod_cast (by omega : 5≤z.m)
      have p : penalty r.parity y=penalty r.parity z := by
        unfold penalty; dsimp [y]; rw [show (z.m-4+z.a)%4=(z.m+z.a)%4 by omega]
      rw [U,U,p]
      dsimp [y];push_cast
      linarith only [mp,v.phase.2]
    by_cases ah : 5<z.a
    · let y : Key := ⟨z.m,z.a-4,z.b,z.c⟩
      have g := ih y (by dsimp [measure,y];omega) (by dsimp [ok,y] at *;omega)
      apply step v g s (k:=10) (by norm_num)
      · dsimp [G,y];push_cast
        have h := mini (a:=(z.a:ℝ)) (b:=(z.b:ℝ)) (c:=(z.a:ℝ)-4) (d:=(z.b:ℝ))
          (by linarith) (by linarith)
        linarith only [rb.2,mul_le_mul_of_nonneg_left h r0.le]
      · have ap : 6≤(z.a:ℝ) := by exact_mod_cast (by omega : 6≤z.a)
        have p : penalty r.parity y=penalty r.parity z := by
          unfold penalty; dsimp [y]
          rw [show (z.a-4)%2=z.a%2 by omega,show (z.m+(z.a-4))%4=(z.m+z.a)%4 by omega]
        rw [U,U,p]
        dsimp [y];push_cast
        linarith only [ap]
    by_cases bh : 7<z.b
    · let y : Key := ⟨z.m,z.a,z.b-4,z.c⟩
      have g := ih y (by dsimp [measure,y];omega) (by dsimp [ok,y] at *;omega)
      apply step v g s (k:=12) (by norm_num)
      · dsimp [G,y];push_cast
        have h := mini (a:=(z.a:ℝ)) (b:=(z.b:ℝ)) (c:=(z.a:ℝ)) (d:=(z.b:ℝ)-4)
          (by linarith) (by linarith)
        linarith only [rb.2,mul_le_mul_of_nonneg_left h r0.le]
      · have bp : 8≤(z.b:ℝ) := by exact_mod_cast (by omega : 8≤z.b)
        have p : penalty r.parity y=penalty r.parity z := rfl
        rw [U,U,p]
        dsimp [y];push_cast
        linarith only [d0,mul_le_mul_of_nonneg_left bp (by linarith : 0≤D)]
    by_cases ch : 2<z.c
    · let y : Key := ⟨z.m,z.a,z.b,if z.c=3 then 1 else z.c-4⟩
      have g := ih y (by dsimp [measure,y];split <;> omega)
        (by dsimp [ok,y] at *;split <;> omega)
      apply step (z:=z) v g s (k:=0) le_rfl (sub_nonpos.mpr le_rfl)
      have p : penalty r.parity y=penalty r.parity z := rfl
      rw [U,U,p]
      dsimp [y]
      split
      · rename_i he;rw [he];push_cast;linarith only [d0]
      · have cp : 3≤(z.c:ℝ) := by exact_mod_cast (by omega : 3≤z.c)
        push_cast
        linarith only [d0,mul_le_mul_of_nonneg_left cp (by linarith : 0≤D)]
    exact small_good hr hl hu (audited hr hz (by omega) (by omega) (by omega) (by omega))

#print axioms global
end PathLaw
