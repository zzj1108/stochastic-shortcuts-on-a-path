import ParityMain

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Shortcuts.Horizon.Split
open Matrix Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r x y : V}

def D := G.adjQ*s.P - s.P*G.adjQ

theorem skew : s.D.transpose = -s.D := by
  rw [D,Matrix.transpose_sub,s.AP_transpose,Matrix.transpose_mul,G.adj_symm,
      s.transpose_P,neg_sub]

theorem flip (x y : V) : s.D y x = -s.D x y :=
  congrArg (fun M : Matrix V V ℚ => M x y) s.skew

theorem ones_right : s.P * onesQ V = 0 := by
  ext x y
  simp [Matrix.mul_apply,onesQ,s.sum_row]

theorem anticommute (h : Moore G 57) : G.adjQ*s.D+s.D*G.adjQ = -s.D := by
  have q : G.adjQ*G.adjQ * s.P + G.adjQ*s.P =
      s.P*(G.adjQ*G.adjQ) + s.P*G.adjQ := by
    rw [← Matrix.add_mul,← Matrix.mul_add,h.walk_equation, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,s.ones_right]
    have z : onesQ V * s.P = 0 := s.ones_mul
    rw [z]
  unfold D
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc G.adjQ s.P,
      Matrix.mul_assoc s.P]
  ext i j
  have w := congrArg (fun M : Matrix V V ℚ => M i j) q
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply] at w ⊢
  linarith only [w]

theorem zero_sum_D (h : Moore G 57) : onesQ V * s.D = 0 := by
  have a : G.adjQ * onesQ V = (57:ℚ) • onesQ V := by
    ext i j
    rw [G.mul_row]
    simp [onesQ,h.deg]
  have t : (onesQ V).transpose = onesQ V := rfl
  have e := congrArg Matrix.transpose a
  rw [Matrix.transpose_mul,t,G.adj_symm,Matrix.transpose_smul,t] at e
  have z : onesQ V * s.P = 0 := s.ones_mul
  rw [D,Matrix.mul_sub,← Matrix.mul_assoc,e,Matrix.smul_mul,z,
      ← Matrix.mul_assoc,z,zero_mul,smul_zero,sub_zero]

theorem row_zero (h : Moore G 57) (a : ∀ y, s.D x y = 0) (y : V) :
    (G.adjQ*s.D) x y = 0 := by
  have t : (s.D*G.adjQ) x y = 0 := by simp [Matrix.mul_apply,a]
  have u := congrArg (fun M : Matrix V V ℚ => M x y) (s.anticommute h)
  simpa only [Matrix.add_apply,t,add_zero,Matrix.neg_apply,a,neg_zero] using u

/-- A nonzero column of the negative spectral component is supported
entirely on vertices with a nonzero discrepancy row. -/
theorem witness_vector (h : Moore G 57) :
    ∃ v : V → ℚ, (∃ x, v x ≠ 0) ∧
      (∀ x, (∑ z ∈ G.N x, v z) = -8 * v x) ∧
      (∀ x, v x ≠ 0 → ∃ y, s.D x y ≠ 0) := by
  let M := G.adjQ*s.D - (7:ℚ) • s.D
  have nz : M ≠ 0 := by
    intro w
    have u := sub_eq_zero.mp w
    have j := congrArg Matrix.transpose u
    rw [Matrix.transpose_mul,s.skew,G.adj_symm,Matrix.transpose_smul,s.skew,
        neg_mul,smul_neg,neg_inj] at j
    have a := s.anticommute h
    rw [u,j] at a
    apply s.no_commute h
    apply sub_eq_zero.mp
    change s.D = 0
    ext i k
    have t := congrArg (fun B : Matrix V V ℚ => B i k) a
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply] at t
    rw [Matrix.zero_apply]; linarith only [t]
  have eq : G.adjQ*M = (-8:ℚ) • M := by
    unfold M
    rw [Matrix.mul_sub,h.on_zero_sum _ (s.zero_sum_D h),Matrix.mul_smul]
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    ring
  obtain ⟨x,y,p⟩ : ∃ x y, M x y ≠ 0 := by
    by_contra! n
    exact nz (Matrix.ext fun i j => n i j)
  refine ⟨fun z => M z y,⟨x,p⟩,?_,?_⟩
  · intro i
    rw [← G.mul_row,eq,Matrix.smul_apply,smul_eq_mul]
  · intro i t
    by_contra! n
    apply t
    simp [M,s.row_zero h n,n]

/-- Some row in the support has eight distinct neighbors in the support. -/
theorem supported_neighbors (h : Moore G 57) :
    ∃ x, (∃ y, s.D x y ≠ 0) ∧ ∃ U : Finset V, U ⊆ G.N x ∧ 8 ≤ U.card ∧
      ∀ u ∈ U, ∃ y, s.D u y ≠ 0 := by
  obtain ⟨v,⟨y,p⟩,eq,supp⟩ := s.witness_vector h
  obtain ⟨x,_,maxi⟩ := exists_max_image univ (fun i => |v i|) ⟨y,mem_univ y⟩
  have pos : 0 < |v x| := lt_of_lt_of_le (abs_pos.mpr p) (maxi y (mem_univ y))
  let U := (G.N x).filter fun z=>v z ≠ 0
  refine ⟨x,supp x (abs_pos.mp pos),U,filter_subset _ _,?_,fun u i=>supp u (mem_filter.mp i).2⟩
  have t : ∑ z ∈ U,v z = ∑ z ∈ G.N x,v z := by
    apply sum_subset (filter_subset _ _)
    intro z q n
    exact by_contra fun nz => n (mem_filter.mpr ⟨q,nz⟩)
  have bnd : (8:ℚ)*|v x| ≤ U.card*|v x| := by
    calc
      _ = |∑ z ∈ U,v z| := by rw [t,eq,abs_mul];norm_num
      _ ≤ ∑ z ∈ U, |v z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ U, |v x| := sum_le_sum fun z _ => maxi z (mem_univ z)
      _ = _ := by simp
  exact_mod_cast (le_of_mul_le_mul_right bnd pos)

#print axioms skew
#print axioms anticommute
#print axioms zero_sum_D
#print axioms row_zero
#print axioms witness_vector
#print axioms supported_neighbors
end Shortcuts.Horizon.Split
