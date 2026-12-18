import FaultMain
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon
open Finset Matrix
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V}

def Net.adjQ (G : Net V) : Matrix V V ℚ := Matrix.of fun x y => if y ∈ G.N x then 1 else 0
def onesQ (V : Type) : Matrix V V ℚ := Matrix.of fun _ _ => 1

omit [Fintype V] in
theorem Net.adj_symm (G : Net V) : G.adjQ.transpose = G.adjQ := by
  ext x y
  have e : x ∈ G.N y ↔ y ∈ G.N x := ⟨fun p=>G.sym p,fun p=>G.sym p⟩
  simp [Net.adjQ,e]

theorem Net.mul_row (G : Net V) (M : Matrix V V ℚ) (x y : V) :
    (G.adjQ*M) x y = ∑ z ∈ G.N x, M z y := by
  simp [Matrix.mul_apply,Net.adjQ,ite_mul]

theorem Moore.walk_equation (h : Moore G 57) :
    G.adjQ * G.adjQ + G.adjQ = (56:ℚ) • (1 : Matrix V V ℚ) + onesQ V := by
  ext x y
  have m : (G.adjQ*G.adjQ) x y = ((G.N x ∩ G.N y).card:ℚ) := by
    rw [G.mul_row]
    have e (z : V) : y ∈ G.N z ↔ z ∈ G.N y := ⟨fun p=>G.sym p,fun p=>G.sym p⟩
    simp only [Net.adjQ,of_apply,e]
    rw [sum_boole]
    congr 2
  rw [Matrix.add_apply,m]
  by_cases t : x=y
  · subst y
    simp [Net.adjQ,G.loop,h.deg,onesQ]
    norm_num
  have a := h.unique x y t
  unfold routes at a
  by_cases u : y ∈ G.N x
  · rw [if_pos u] at a
    simp [Net.adjQ,u,onesQ,Matrix.one_apply,t,show (G.N x ∩ G.N y).card = 0 by omega]
  · rw [if_neg u] at a
    simp [Net.adjQ,u,onesQ,Matrix.one_apply,t,show (G.N x ∩ G.N y).card = 1 by omega]

theorem matrix_proj_trace (X : Matrix V V ℚ) (t : ℚ) (ht : t ≠ 0) (q : X*X=t • X) :
    ∃ n : ℕ, X.trace = t*(n:ℚ) := by
  let Y := t⁻¹ • X
  have idm : Y*Y=Y := by
    unfold Y
    rw [Matrix.smul_mul,Matrix.mul_smul,q,smul_smul,smul_smul]
    congr 1
    field_simp
  have i : IsIdempotentElem (Matrix.toLin' Y) := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.toLin'_mul,idm]
  obtain ⟨p,hp⟩ := (LinearMap.isProj_iff_isIdempotentElem _).mpr i
  have e := hp.trace
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ V),LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin'] at e
  refine ⟨Module.finrank ℚ p,?_⟩
  rw [← e]
  unfold Y
  rw [Matrix.trace_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ht,one_mul]

theorem Moore.on_zero_sum (h : Moore G 57) (P : Matrix V V ℚ) (z : onesQ V * P = 0) :
    G.adjQ*(G.adjQ*P)=(56:ℚ) • P - G.adjQ*P := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Matrix.mul_assoc,← Matrix.add_mul,h.walk_equation,Matrix.add_mul,z,
      Matrix.smul_mul,one_mul,add_zero]

theorem Moore.spectral_split (h : Moore G 57) (P : Matrix V V ℚ) (s : ℚ) (hs : s ≠ 0)
    (sq : P*P=s • P) (z : onesQ V * P = 0) (c : G.adjQ*P=P*G.adjQ) :
    ∃ n m : ℕ, P.trace = s*((n:ℚ)+m) ∧ (G.adjQ*P).trace = s*(7*(n:ℚ) - 8*m) := by
  let T := G.adjQ*P
  have u : T*P=s • T := by unfold T; rw [Matrix.mul_assoc,sq,Matrix.mul_smul]
  have v : P*T=s • T := by
    change P*(G.adjQ*P)=_
    rw [← Matrix.mul_assoc,← c];exact u
  have w : T*T=s • ((56:ℚ) • P - T) := by
    change (G.adjQ*P)*T=_
    rw [Matrix.mul_assoc,v,Matrix.mul_smul]
    exact congrArg (fun M => s • M) (h.on_zero_sum P z)
  have a : (T+(8:ℚ) • P)*(T+(8:ℚ) • P)=(15*s) • (T+(8:ℚ) • P) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul,u,v,w,sq]
    ext x y
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  have b : ((7:ℚ) • P-T)*((7:ℚ) • P-T)=(15*s) • ((7:ℚ) • P-T) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    simp only [Matrix.smul_mul,Matrix.mul_smul,u,v,w,sq]
    ext x y
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  have p : 15*s ≠ 0 := mul_ne_zero (by norm_num) hs
  obtain ⟨n,i⟩ := matrix_proj_trace _ _ p a
  obtain ⟨m,j⟩ := matrix_proj_trace _ _ p b
  rw [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at i
  rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at j
  change ∃ n m : ℕ, P.trace = s*((n:ℚ)+m) ∧ T.trace = s*(7*(n:ℚ)-8*m)
  exact ⟨n,m,by linarith only [i,j],by linarith only [i,j]⟩

theorem Moore.trace_test (h : Moore G 57) (P : Matrix V V ℚ)
    (sq : P*P=(56:ℚ) • P) (z : onesQ V * P = 0) (c : G.adjQ*P=P*G.adjQ) :
    ∃ n : ℕ, (G.adjQ*P).trace + 8*P.trace = 840*(n:ℚ) := by
  obtain ⟨n,m,i,j⟩ := h.spectral_split P 56 (by norm_num) sq z c
  exact ⟨n,by rw [i,j];ring⟩

#print axioms Net.adj_symm
#print axioms Net.mul_row
#print axioms Moore.walk_equation
#print axioms matrix_proj_trace
#print axioms Moore.on_zero_sum
#print axioms Moore.spectral_split
#print axioms Moore.trace_test
end Shortcuts.Horizon
