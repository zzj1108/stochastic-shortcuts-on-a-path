import Trace58

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon
open Finset Matrix
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V}

/-- An equitable partition, recorded as the cell through each vertex. -/
structure Cells (G : Net V) where
  cell : V → Finset V
  self : ∀ x, x ∈ cell x
  agree : ∀ {x z}, z ∈ cell x → cell z = cell x
  regular : ∀ {x z}, z ∈ cell x → ∀ y, (G.N z ∩ cell y).card = (G.N x ∩ cell y).card

namespace Cells
variable (c : Cells G)

def avg : Matrix V V ℚ :=
  Matrix.of fun x y => if y ∈ c.cell x then ((c.cell x).card:ℚ)⁻¹ else 0

omit [Fintype V] in
theorem mem {x y : V} : y ∈ c.cell x ↔ x ∈ c.cell y := by
  constructor <;> intro a <;> rw [c.agree a] <;> apply c.self

omit [Fintype V] in
theorem symm : c.avg.transpose=c.avg := by
  ext x y
  by_cases t : y ∈ c.cell x
  · simp only [Matrix.transpose_apply,avg,of_apply,if_pos t,if_pos (c.self x),c.agree t]
  · simp [avg,t,mt (c.mem).mpr t]

theorem row_sum (x : V) : ∑ y, c.avg x y=1 := by
  have g : ((c.cell x).card:ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x,c.self x⟩).ne'
  simp [avg]; exact mul_inv_cancel₀ g

theorem average (M : Matrix V V ℚ)
    (h : ∀ x z, z ∈ c.cell x → ∀ y, M z y = M x y) : c.avg * M = M := by
  ext x y
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z, c.avg x z * M x y := by
      apply sum_congr rfl
      intro z _
      by_cases a : z ∈ c.cell x
      · rw [h x z a]
      · simp [avg,a]
    _ = _ := by rw [← sum_mul,c.row_sum,one_mul]

theorem sq : c.avg*c.avg = c.avg := by
  apply c.average
  intro x z a y
  simp [avg,c.agree a]

theorem entry (x y : V) :
    (G.adjQ*c.avg) x y = ((G.N x ∩ c.cell y).card:ℚ)*((c.cell y).card:ℚ)⁻¹ := by
  rw [G.mul_row]
  have a (z : V) : c.avg z y = c.avg y z := congrArg (fun M : Matrix V V ℚ => M y z) c.symm
  simp_rw [a]
  simp only [avg,of_apply,← sum_filter,sum_const,nsmul_eq_mul]
  congr 3

theorem commute : G.adjQ*c.avg = c.avg*G.adjQ := by
  have a : c.avg*(G.adjQ*c.avg) = G.adjQ*c.avg := by
    apply c.average
    intro x z hz y
    rw [c.entry,c.entry,c.regular hz]
  have b := congrArg Matrix.transpose a
  simp only [Matrix.transpose_mul,c.symm,G.adj_symm,Matrix.mul_assoc] at b
  exact a.symm.trans b

theorem criterion (h : Moore G 57) :
    ∃ n m : ℕ, (Fintype.card V:ℚ)-c.avg.trace = (n:ℚ)+m ∧
      (G.adjQ*c.avg).trace = 8*(m:ℚ)-7*n := by
  have a : (1-c.avg)*(1-c.avg)=(1:ℚ) • (1-c.avg) := by
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,c.sq,sub_self,sub_zero,one_smul]
  have b : onesQ V * (1-c.avg) = 0 := by
    rw [Matrix.mul_sub,mul_one,sub_eq_zero]
    ext x y
    rw [Matrix.mul_apply]
    have t (z : V) : c.avg z y = c.avg y z := congrArg (fun M : Matrix V V ℚ => M y z) c.symm
    simp only [onesQ,Matrix.of_apply,one_mul,t,c.row_sum]
  have d : G.adjQ*(1-c.avg)=(1-c.avg)*G.adjQ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one,c.commute]
  obtain ⟨n,m,i,j⟩ := h.spectral_split (1-c.avg) 1 (by norm_num) a b d
  have t : G.adjQ.trace = 0 := by simp [Matrix.trace,Matrix.diag,Net.adjQ,G.loop]
  rw [Matrix.trace_sub,Matrix.trace_one,one_mul] at i
  rw [Matrix.mul_sub,mul_one,Matrix.trace_sub,t,one_mul] at j
  exact ⟨n,m,i,by linarith⟩

theorem independent_cells (h : Moore G 57) (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (r : ℕ) (cnt : c.avg.trace = (r:ℚ)) :
    r % 15 = 10 := by
  have e : (G.adjQ*c.avg).trace=0 := by
    apply sum_eq_zero
    intro x _
    change (G.adjQ*c.avg) x x = 0
    rw [c.entry,disjoint_iff_inter_eq_empty.mp (free x)]
    simp
  obtain ⟨n,m,i,j⟩ := c.criterion h
  rw [cnt,sz] at i
  rw [e] at j
  have v : 3250 = r+n+m := by
    have : (3250:ℚ) = r+(n:ℚ)+m := by push_cast at i; linarith
    exact_mod_cast this
  have u : 8*m=7*n := by
    have : 8*(m:ℚ)=7*n := by linarith
    exact_mod_cast this
  omega

#print axioms row_sum
#print axioms sq
#print axioms entry
#print axioms commute
#print axioms criterion
#print axioms independent_cells
theorem count_cells : c.avg.trace = ((univ.image c.cell).card:ℚ) := by
  unfold Matrix.trace
  rw [← sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem c.cell)]
  calc
    _ = ∑ _ ∈ univ.image c.cell, (1:ℚ) := by
      apply sum_congr rfl
      intro S h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      have e : univ.filter (fun z => c.cell z = c.cell x) = c.cell x := by
        ext z
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun f=> f ▸ c.self z, fun h=>c.agree h⟩
      rw [e,← c.row_sum x]
      simp only [avg,Matrix.of_apply,← sum_filter,filter_mem_eq_inter,univ_inter]
      apply sum_congr rfl
      intro y hy
      simp [Matrix.diag,avg,c.self,c.agree hy,hy]
    _ = _ := by simp

theorem color_count (h : Moore G 57) (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) :
    (univ.image c.cell).card % 15 = 10 :=
  c.independent_cells h sz free _ c.count_cells

#print axioms count_cells
#print axioms color_count
end Cells
end Shortcuts.Horizon
