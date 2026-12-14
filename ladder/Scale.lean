import Model
import Costs
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
namespace Ladder
attribute [local irreducible] cost
def base (t : ℤ) : Layout := ⟨(t,5*t),(t,7*t+1),(3*t,7*t+1)⟩
theorem legal_base {t : ℤ} (u : 2≤t) : legal (8*t+2) (base t) := by
  simp only [legal,valid,base,ne_eq,Prod.mk.injEq];omega
def slide (t : ℤ) : Layout := ⟨(t,5*t),(t,7*t+1),(3*t+1,7*t+1)⟩
theorem legal_slide {t : ℤ} (u : 2≤t) : legal (8*t+2) (slide t) := by
  simp only [legal,valid,slide,ne_eq,Prod.mk.injEq];omega
def outward (t : ℤ) : Layout := ⟨(t+(-1),5*t),(t+(-1),7*t+1),(3*t,7*t+1)⟩
theorem legal_outward {t : ℤ} (u : 2≤t) : legal (8*t+2) (outward t) := by
  simp only [legal,valid,outward,ne_eq,Prod.mk.injEq];omega
def inward (t : ℤ) : Layout := ⟨(t+1,5*t),(t+1,7*t+1),(3*t,7*t+1)⟩
theorem legal_inward {t : ℤ} (u : 2≤t) : legal (8*t+2) (inward t) := by
  simp only [legal,valid,inward,ne_eq,Prod.mk.injEq];omega
def twice (t : ℤ) : Layout := ⟨(t,5*t),(t,7*t+1),(3*t+2,7*t+1)⟩
theorem legal_twice {t : ℤ} (u : 2≤t) : legal (8*t+2) (twice t) := by
  simp only [legal,valid,twice,ne_eq,Prod.mk.injEq];omega
theorem gaps_slide {t : ℤ} (u : 2≤t) :
    2*(single (8*t+2) (base t)-single (8*t+2) (slide t))=-10*t^2-4*t ∧
    2*(double (8*t+2) (base t)-double (8*t+2) (slide t))=7*t^2+t+2 ∧
    2*(triple (8*t+2) (base t)-triple (8*t+2) (slide t))=-2*t := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,base,slide]
    have eq := cost00 u
    simp only [interp] at eq
    have r0 := cost01 u
    simp only [interp] at r0
    have r1 := cost02 u
    simp only [interp] at r1
    have r2 := cost07 u
    simp only [interp] at r2
    linarith only [eq,r0,r1,r2]
  · simp only [double,base,slide]
    have eq := cost03 u
    simp only [interp] at eq
    have r0 := cost04 u
    simp only [interp] at r0
    have r1 := cost05 u
    simp only [interp] at r1
    have r2 := cost08 u
    simp only [interp] at r2
    have r3 := cost09 u
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [triple,base,slide]
    have eq := cost06 u
    simp only [interp] at eq
    have r0 := cost10 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_slide (t x : ℝ) := (-10*t^2-4*t)+(7*t^2+t+2)*x+(-2*t)*x^2
theorem formula_slide {t : ℤ} (u : 2≤t) (x : ℝ) :
    2*delta (8*t+2) (base t) (slide t) x=q_slide t x := by
  obtain ⟨p,q,r⟩ := gaps_slide u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_slide
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_slide

theorem gaps_outward {t : ℤ} (u : 2≤t) :
    2*(single (8*t+2) (base t)-single (8*t+2) (outward t))=-13*t^2-5*t ∧
    2*(double (8*t+2) (base t)-double (8*t+2) (outward t))=-5*t^2-7*t ∧
    2*(triple (8*t+2) (base t)-triple (8*t+2) (outward t))=t^2-t-2 := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,base,outward]
    have eq := cost00 u
    simp only [interp] at eq
    have r0 := cost01 u
    simp only [interp] at r0
    have r1 := cost02 u
    simp only [interp] at r1
    have r2 := cost11 u
    simp only [interp] at r2
    have r3 := cost12 u
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [double,base,outward]
    have eq := cost03 u
    simp only [interp] at eq
    have r0 := cost04 u
    simp only [interp] at r0
    have r1 := cost05 u
    simp only [interp] at r1
    have r2 := cost13 u
    simp only [interp] at r2
    have r3 := cost14 u
    simp only [interp] at r3
    have r4 := cost15 u
    simp only [interp] at r4
    linarith only [eq,r0,r1,r2,r3,r4]
  · simp only [triple,base,outward]
    have eq := cost06 u
    simp only [interp] at eq
    have r0 := cost16 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_outward (t x : ℝ) := (-13*t^2-5*t)+(-5*t^2-7*t)*x+(t^2-t-2)*x^2
theorem formula_outward {t : ℤ} (u : 2≤t) (x : ℝ) :
    2*delta (8*t+2) (base t) (outward t) x=q_outward t x := by
  obtain ⟨p,q,r⟩ := gaps_outward u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_outward
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_outward

theorem gaps_inward {t : ℤ} (u : 2≤t) :
    2*(single (8*t+2) (base t)-single (8*t+2) (inward t))=13*t^2-21*t-4 ∧
    2*(double (8*t+2) (base t)-double (8*t+2) (inward t))=5*t^2-39*t-2 ∧
    2*(triple (8*t+2) (base t)-triple (8*t+2) (inward t))=-t^2-9*t-4 := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,base,inward]
    have eq := cost00 u
    simp only [interp] at eq
    have r0 := cost01 u
    simp only [interp] at r0
    have r1 := cost02 u
    simp only [interp] at r1
    have r2 := cost17 u
    simp only [interp] at r2
    have r3 := cost18 u
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [double,base,inward]
    have eq := cost03 u
    simp only [interp] at eq
    have r0 := cost04 u
    simp only [interp] at r0
    have r1 := cost05 u
    simp only [interp] at r1
    have r2 := cost19 u
    simp only [interp] at r2
    have r3 := cost20 u
    simp only [interp] at r3
    have r4 := cost21 u
    simp only [interp] at r4
    linarith only [eq,r0,r1,r2,r3,r4]
  · simp only [triple,base,inward]
    have eq := cost06 u
    simp only [interp] at eq
    have r0 := cost22 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_inward (t x : ℝ) := (13*t^2-21*t-4)+(5*t^2-39*t-2)*x+(-t^2-9*t-4)*x^2
theorem formula_inward {t : ℤ} (u : 2≤t) (x : ℝ) :
    2*delta (8*t+2) (base t) (inward t) x=q_inward t x := by
  obtain ⟨p,q,r⟩ := gaps_inward u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_inward
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_inward

theorem gaps_twice {t : ℤ} (u : 3≤t) :
    2*(single (8*t+2) (base t)-single (8*t+2) (twice t))=-20*t^2-20*t ∧
    2*(double (8*t+2) (base t)-double (8*t+2) (twice t))=16*t^2-20*t+6 ∧
    2*(triple (8*t+2) (base t)-triple (8*t+2) (twice t))=-14*t-2 := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,base,twice]
    have eq := cost00 (by omega : 2≤t)
    simp only [interp] at eq
    have r0 := cost01 (by omega : 2≤t)
    simp only [interp] at r0
    have r1 := cost02 (by omega : 2≤t)
    simp only [interp] at r1
    have r2 := cost23 (by omega : 2≤t)
    simp only [interp] at r2
    linarith only [eq,r0,r1,r2]
  · simp only [double,base,twice]
    have eq := cost03 (by omega : 2≤t)
    simp only [interp] at eq
    have r0 := cost04 (by omega : 2≤t)
    simp only [interp] at r0
    have r1 := cost05 (by omega : 2≤t)
    simp only [interp] at r1
    have r2 := cost24 (by omega : 2≤t)
    simp only [interp] at r2
    have r3 := cost25 (by omega : 2≤t)
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [triple,base,twice]
    have eq := cost06 (by omega : 2≤t)
    simp only [interp] at eq
    have r0 := cost26 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_twice (t x : ℝ) := (-20*t^2-20*t)+(16*t^2-20*t+6)*x+(-14*t-2)*x^2
theorem formula_twice {t : ℤ} (u : 3≤t) (x : ℝ) :
    2*delta (8*t+2) (base t) (twice t) x=q_twice t x := by
  obtain ⟨p,q,r⟩ := gaps_twice u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_twice
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_twice

end Ladder
