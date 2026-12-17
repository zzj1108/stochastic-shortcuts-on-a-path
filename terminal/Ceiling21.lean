import Odds21
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section
namespace Reentry.Terminal
variable {H k : ℕ} {v w : Profile} {x y z : ℝ}

/-- Exact aggregation of a monotone three-item payoff table, with the empty payoff zero. -/
def Table (H : ℕ) (v : Profile) : Prop := ∃ a b c d e f : ℕ,
  v.s=a+b+c ∧ v.t=d+e+f ∧ v.u≤H ∧
  a≤d ∧ b≤d ∧ a≤e ∧ c≤e ∧ b≤f ∧ c≤f ∧ d≤v.u ∧ e≤v.u ∧ f≤v.u

theorem path_table {n : ℕ} (p : Path.feasible n v) : Table (Path.capacity n) v := by
  obtain ⟨a,b,c,_,rfl⟩:=p
  refine ⟨Path.saving [a],Path.saving [b],Path.saving [c],Path.saving [a,b],
    Path.saving [a,c],Path.saving [b,c],rfl,rfl,Path.saved_le _,?_⟩
  simp only [Path.triple]
  repeat' first | constructor | apply Path.mono; simp

theorem Table.limits (h : Table H v) :
    v.s≤v.t ∧ v.t≤3*v.u ∧ v.u≤H ∧ (v.s=v.t → ∃ a : ℕ, v.s=3*a) := by
  obtain ⟨a,b,c,d,e,f,h⟩:=h
  refine ⟨by omega,by omega,by omega,fun _=>⟨a,by omega⟩⟩

def budget (v w : Profile) := A v w+B v w+3*C v w

theorem cap (h : Table H v) (j : Table H w) :
    budget v w≤3*(H:ℤ) ∧
    (budget v w=3*(H:ℤ) → ∃ i l : ℤ, A v w=3*i ∧ B v w=3*l) := by
  obtain ⟨s,t,u,g⟩:=h.limits
  obtain ⟨a,b,c,_⟩:=j.limits
  unfold budget A B C
  refine ⟨by omega,fun eq=>?_⟩
  obtain ⟨i,e⟩:=g (by omega)
  exact ⟨i,(w.u:ℤ)-i,by omega,by omega⟩

theorem identity21 (v w : Profile) (k : ℕ) :
    budget v w=localA v w k+localB v w k*((k:ℤ)+1)+C v w*((k:ℤ)^2+2*k+3) := by
  unfold budget localA localB
  ring

theorem base_cap (h : Table H v) (j : Table H w) (r : Return v w x y z)
    (l : (k:ℝ)≤x) : (k+1)*(k+2)+2 ≤ 3*H := by
  obtain ⟨c,a,b,_⟩:=integer_test r l
  have f:0≤(k:ℤ)+1:=by omega
  have g:0≤(k:ℤ)^2+2*k+3:=by positivity
  have q:((k:ℤ)+1)*(k+2)+2≤3*H := by
    linarith only [(cap h j).1,identity21 v w k,a,
      mul_le_mul_of_nonneg_right b f,mul_le_mul_of_nonneg_right c g]
  exact_mod_cast q

/-- The unit of slack here uses the individual states, not just three aggregate bounds. -/
theorem strict_cap (h : Table H v) (j : Table H w) (r : Return v w x y z)
    (l : (k:ℝ)<x) : (k+2)*(k+3)+2 ≤ 3*H := by
  obtain ⟨c,_,_,d⟩:=integer_test r l.le
  obtain ⟨a,b⟩:=d l
  have f:0≤(k:ℤ)+1:=by omega
  have g:0≤(k:ℤ)^2+2*k+3:=by positivity
  obtain ⟨cp,eq⟩:=cap h j
  by_contra! bad
  have lo:3*(H:ℤ)<((k:ℤ)+2)*(k+3)+2:=by exact_mod_cast bad
  have hi:3*(H:ℤ)≤((k:ℤ)+2)*(k+3)+1:=by omega
  have id:=identity21 v w k
  have e:localA v w k+localB v w k+C v w≤5 := by
    linarith only [id,cp,hi,
      mul_le_mul_of_nonneg_right b (Int.natCast_nonneg k),
      mul_le_mul_of_nonneg_right c (by positivity : 0≤(k:ℤ)^2+2*k+2)]
  have ca : C v w=1 := by omega
  have ba : localB v w k=3 := by omega
  have aa : localA v w k=1 := by omega
  rw [aa,ba,ca] at id
  obtain ⟨i,j',ai,bj⟩:=eq (by linarith only [id,hi,cp])
  unfold localA at aa
  unfold localB at ba
  rw [ca,ai,bj] at aa
  rw [ca,bj] at ba
  have s : 3*(3*j'^2-4*i)=5 := by
    nlinarith only [aa,ba,congrArg (fun u:ℤ=>u^2) ba]
  omega

#print axioms path_table
#print axioms base_cap
#print axioms strict_cap
end Reentry.Terminal
