import Jet28
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}

def Poly28 (f : ℝ → ℝ) := ∃ P : Polynomial ℝ, ∀ t : ℝ, f t=P.eval t

variable {f g : ℝ → ℝ}
theorem Poly28.const (a : ℝ) : Poly28 (fun _=>a) :=
  ⟨Polynomial.C a,fun t=>by simp⟩
theorem Poly28.id : Poly28 (fun t=>t) :=
  ⟨Polynomial.X,fun t=>by simp⟩
theorem Poly28.add (hf : Poly28 f) (hg : Poly28 g) : Poly28 (fun t=>f t+g t) := by
  obtain ⟨P,hP⟩:=hf
  obtain ⟨Q,hQ⟩:=hg
  exact ⟨P+Q,fun t=>by simp [hP,hQ]⟩
theorem Poly28.mul (hf : Poly28 f) (hg : Poly28 g) : Poly28 (fun t=>f t*g t) := by
  obtain ⟨P,hP⟩:=hf
  obtain ⟨Q,hQ⟩:=hg
  exact ⟨P*Q,fun t=>by simp [hP,hQ]⟩
theorem Poly28.sub (hf : Poly28 f) (hg : Poly28 g) : Poly28 (fun t=>f t-g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Poly28.const (-1)).mul hg)

def InPoly28 (u : ℝ → Input5) :=
  Poly28 (fun p=>(u p).1) ∧ Poly28 (fun p=>(u p).2.1) ∧ Poly28 (fun p=>(u p).2.2.1) ∧
  Poly28 (fun p=>(u p).2.2.2.1) ∧ Poly28 (fun p=>(u p).2.2.2.2)

abbrev Arg28 := Input5 × Input5 × Input5
def Reg28 (F : Input5→ℝ) : Prop := Continuous F ∧
  (∀ u, InPoly28 u → Poly28 (fun p=>F (u p))) ∧
  ∃ D : Arg28→ℝ, Continuous D ∧ ∀ (v w z : Input5) (t : ℝ), v=w+t • z →
    F v=F w+t*D (v,w,z)

namespace Reg28
variable {F G : Input5→ℝ}
theorem const (a : ℝ) : Reg28 (fun _=>a) :=
  ⟨continuous_const,fun _ _=>Poly28.const a,fun _=>0,continuous_const,by intros;simp⟩
theorem coord0 : Reg28 (fun v=>v.1) := by
  refine ⟨by fun_prop,fun u h=>h.1,fun b=>b.2.2.1,by fun_prop,?_⟩
  rintro _ w z t rfl
  simp
theorem coord1 : Reg28 (fun v=>v.2.1) := by
  refine ⟨by fun_prop,fun u h=>h.2.1,fun b=>b.2.2.2.1,by fun_prop,?_⟩
  rintro _ w z t rfl
  simp
theorem coord2 : Reg28 (fun v=>v.2.2.1) := by
  refine ⟨by fun_prop,fun u h=>h.2.2.1,fun b=>b.2.2.2.2.1,by fun_prop,?_⟩
  rintro _ w z t rfl
  simp
theorem coord3 : Reg28 (fun v=>v.2.2.2.1) := by
  refine ⟨by fun_prop,fun u h=>h.2.2.2.1,fun b=>b.2.2.2.2.2.1,by fun_prop,?_⟩
  rintro _ w z t rfl
  simp
theorem coord4 : Reg28 (fun v=>v.2.2.2.2) := by
  refine ⟨by fun_prop,fun u h=>h.2.2.2.2,fun b=>b.2.2.2.2.2.2,by fun_prop,?_⟩
  rintro _ w z t rfl
  simp
theorem add (h : Reg28 F) (k : Reg28 G) : Reg28 (fun u=>F u+G u) := by
  obtain ⟨d,c0,s0⟩:=h.2.2
  obtain ⟨e,c1,s1⟩:=k.2.2
  refine ⟨h.1.add k.1,fun u a0=>(h.2.1 u a0).add (k.2.1 u a0),fun b=>d b+e b,c0.add c1,?_⟩
  intro v w z t a0
  dsimp only
  rw [s0 v w z t a0,s1 v w z t a0];ring

theorem mul (h : Reg28 F) (k : Reg28 G) : Reg28 (fun u=>F u*G u) := by
  obtain ⟨d,c0,s0⟩:=h.2.2
  obtain ⟨e,c1,s1⟩:=k.2.2
  refine ⟨h.1.mul k.1,fun u a0=>(h.2.1 u a0).mul (k.2.1 u a0),
    fun b=>d b*G b.1+F b.2.1*e b,?_,?_⟩
  · exact (c0.mul (k.1.comp continuous_fst)).add ((h.1.comp (continuous_fst.comp continuous_snd)).mul c1)
  intro v w z t a0
  dsimp only
  rw [s0 v w z t a0,s1 v w z t a0];ring

theorem neg (h : Reg28 F) : Reg28 (fun u=> -F u) := by
  simpa only [neg_one_mul] using (const (-1)).mul h
theorem sub (h : Reg28 F) (k : Reg28 G) : Reg28 (fun u=>F u-G u) := by
  simpa only [sub_eq_add_neg] using h.add k.neg
theorem divc (a : ℝ) (h : Reg28 F) : Reg28 (fun u=>F u/a) := by
  simpa only [div_eq_mul_inv] using h.mul (const a⁻¹)
theorem sq (h : Reg28 F) : Reg28 (fun u=>(F u)^2) := by
  simpa only [pow_two] using h.mul h
end Reg28

#print axioms Reg28.mul
end
end LimitPath
