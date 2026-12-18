import Distance32
import States
import Motion
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

def data (u : Trio) : Table :=
  ⟨single (u 0),single (u 1),single (u 2),score u [0,1],score u [0,2],score u [1,2],U u⟩

def expected (u : Trio) (p q r : ℝ) := bill (data u) p q r
def Wins (u : Trio) (p q r : ℝ) := u∈box 3 ∧ ∀ v∈box 3, expected u p q r ≤ expected v p q r

theorem exists_winner (p q r : ℝ) : ∃ u, Wins u p q r := by
  have c (s : Labels) : Continuous (fun u : Trio => score u s) := state_cont s
  have e (i : Fin 3) : Continuous (fun u : Trio => single (u i)) := c [i]
  have h : Continuous (fun u : Trio => expected u p q r) := by
    simp only [expected,data,bill,U]
    have c₁:=c [0,1]
    have c₂:=c [0,2]
    have c₃:=c [1,2]
    have c₄:=c [0,1,2]
    have e₀:=e 0
    have e₁:=e 1
    have e₂:=e 2
    fun_prop
  obtain ⟨u,hu,f⟩ := (compact_box 3).exists_isMinOn ⟨_,origin 3⟩ h.continuousOn
  exact ⟨u,hu,fun _ hv=>f hv⟩

theorem diagonal (e : area base=1/3) (u : Trio) : basePrice (data u) = energy u P := by
  have h:=expansion u P
  unfold refCost S T at h
  rw [e] at h
  simp only [basePrice,bill,data]
  linarith only [h]

theorem bounds_score (e : area base=1/3) (u : Trio) (s : Labels) :
    InUnit (score u s) := by
  have reg:=regular u s (w:=0) le_rfl
  have z : Regular (fun _ _ => 0) := by
    constructor <;> intro i x y <;> simp [abs_nonneg]
  have l := area_le (c:=0) z reg (fun x y=>by simpa using (good u s (w:=0) le_rfl).pos x y)
  have f := area_le (c:=0) reg line_reg (fun x y=>by simpa [base] using direct u 0 s x y)
  have a : area (fun _ _=>0) = 0 := by simp [area,unit]
  unfold score InUnit
  constructor <;> linarith only [l,f,a,e]

theorem bounded (e : area base=1/3) (u : Trio) : Bounded (data u) :=
  ⟨bounds_score e u [0],bounds_score e u [1],bounds_score e u [2],
   bounds_score e u [0,1],bounds_score e u [0,2],bounds_score e u [1,2],bounds_score e u [0,1,2]⟩

def Near (u v : Trio) (d : ℝ) :=
  ∀ i, |(u i).1-(v i).1|≤d ∧ |(u i).2-(v i).2|≤d

variable {u v : Trio} {d : ℝ}
theorem shift_cost (h : Near u v d) (s : Labels) : score u s ≤ score v s + s.length*(2*d) := by
  have j : total (shift u v) s ≤ s.length*(2*d) := by
    unfold total
    induction s with
    | nil => simp
    | cons i s ih =>
      have a:=h i
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,shift]
      rw [abs_sub_comm (v i).1]
      linarith only [a.1,a.2,ih]
  exact (area_le (regular _ _ le_rfl) (regular _ _ le_rfl) (state_shift u v s le_rfl)).trans
    (add_le_add_left j _)

theorem cost_close (h : Near u v d) (s : Labels) (l : s.length≤3) :
    |score u s - score v s| ≤ 6*d := by
  have hd:=(abs_nonneg _).trans (h 0).1
  have k : Near v u d := fun i => ⟨by rw [abs_sub_comm];exact (h i).1,by rw [abs_sub_comm];exact (h i).2⟩
  have j : (s.length:ℝ)≤3 := by exact_mod_cast l
  have f:=mul_le_mul_of_nonneg_right j hd
  rw [abs_le]
  constructor <;> linarith only [f,shift_cost h s,shift_cost k s]

theorem data_close (h : Near u v d) : Close (data u) (data v) (6*d) :=
  ⟨cost_close h [0] (by decide),cost_close h [1] (by decide),cost_close h [2] (by decide),
   cost_close h [0,1] (by decide),cost_close h [0,2] (by decide),cost_close h [1,2] (by decide),
   cost_close h [0,1,2] (by decide)⟩

#print axioms exists_winner
#print axioms bounded
#print axioms data_close
end Spread32
end
end LimitPath
