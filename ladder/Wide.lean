import Model
import Costs
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
namespace Ladder
attribute [local irreducible] cost
def center (t : ℤ) : Layout := ⟨(40*t,200*t),(40*t,280*t+1),(120*t,280*t+1)⟩
theorem legal_center {t : ℤ} (u : 2≤t) : legal (320*t+2) (center t) := by
  simp only [legal,valid,center,ne_eq,Prod.mk.injEq];omega
def low (t : ℤ) : Layout := ⟨(42*t,200*t),(42*t,280*t+1),(120*t,280*t+1)⟩
theorem legal_low {t : ℤ} (u : 2≤t) : legal (320*t+2) (low t) := by
  simp only [legal,valid,low,ne_eq,Prod.mk.injEq];omega
def mid (t : ℤ) : Layout := ⟨(40*t,200*t),(40*t,280*t+1),(122*t,280*t+1)⟩
theorem legal_mid {t : ℤ} (u : 2≤t) : legal (320*t+2) (mid t) := by
  simp only [legal,valid,mid,ne_eq,Prod.mk.injEq];omega
def high (t : ℤ) : Layout := ⟨(38*t,200*t),(38*t,280*t+1),(120*t,280*t+1)⟩
theorem legal_high {t : ℤ} (u : 2≤t) : legal (320*t+2) (high t) := by
  simp only [legal,valid,high,ne_eq,Prod.mk.injEq];omega
theorem gaps_low {t : ℤ} (u : 2≤t) :
    6*(single (320*t+2) (center t)-single (320*t+2) (low t))=118820*t^3-1941*t^2-17*t ∧
    6*(double (320*t+2) (center t)-double (320*t+2) (low t))=38688*t^3-4341*t^2+231*t ∧
    6*(triple (320*t+2) (center t)-triple (320*t+2) (low t))=-13670*t^3-966*t^2-10*t := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,center,low]
    have eq := cost27 u
    simp only [interp] at eq
    have r0 := cost28 u
    simp only [interp] at r0
    have r1 := cost29 u
    simp only [interp] at r1
    have r2 := cost34 u
    simp only [interp] at r2
    have r3 := cost35 u
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [double,center,low]
    have eq := cost30 u
    simp only [interp] at eq
    have r0 := cost31 u
    simp only [interp] at r0
    have r1 := cost32 u
    simp only [interp] at r1
    have r2 := cost36 u
    simp only [interp] at r2
    have r3 := cost37 u
    simp only [interp] at r3
    have r4 := cost38 u
    simp only [interp] at r4
    linarith only [eq,r0,r1,r2,r3,r4]
  · simp only [triple,center,low]
    have eq := cost33 u
    simp only [interp] at eq
    have r0 := cost39 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_low (t x : ℝ) := (118820*t^3-1941*t^2-17*t)+(38688*t^3-4341*t^2+231*t)*x+(-13670*t^3-966*t^2-10*t)*x^2
theorem formula_low {t : ℤ} (u : 2≤t) (x : ℝ) :
    6*delta (320*t+2) (center t) (low t) x=q_low t x := by
  obtain ⟨p,q,r⟩ := gaps_low u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_low
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_low

theorem gaps_mid {t : ℤ} (u : 2≤t) :
    6*(single (320*t+2) (center t)-single (320*t+2) (mid t))=-97430*t^3-966*t^2-4*t ∧
    6*(double (320*t+2) (center t)-double (320*t+2) (mid t))=84258*t^3-9594*t^2-246*t ∧
    6*(triple (320*t+2) (center t)-triple (320*t+2) (mid t))=-2400*t^3+717*t^2-3*t := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,center,mid]
    have eq := cost27 u
    simp only [interp] at eq
    have r0 := cost28 u
    simp only [interp] at r0
    have r1 := cost29 u
    simp only [interp] at r1
    have r2 := cost40 u
    simp only [interp] at r2
    linarith only [eq,r0,r1,r2]
  · simp only [double,center,mid]
    have eq := cost30 u
    simp only [interp] at eq
    have r0 := cost31 u
    simp only [interp] at r0
    have r1 := cost32 u
    simp only [interp] at r1
    have r2 := cost41 u
    simp only [interp] at r2
    have r3 := cost42 u
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [triple,center,mid]
    have eq := cost33 u
    simp only [interp] at eq
    have r0 := cost43 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_mid (t x : ℝ) := (-97430*t^3-966*t^2-4*t)+(84258*t^3-9594*t^2-246*t)*x+(-2400*t^3+717*t^2-3*t)*x^2
theorem formula_mid {t : ℤ} (u : 2≤t) (x : ℝ) :
    6*delta (320*t+2) (center t) (mid t) x=q_mid t x := by
  obtain ⟨p,q,r⟩ := gaps_mid u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_mid
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_mid

theorem gaps_high {t : ℤ} (u : 2≤t) :
    6*(single (320*t+2) (center t)-single (320*t+2) (high t))=-130820*t^3+1899*t^2+17*t ∧
    6*(double (320*t+2) (center t)-double (320*t+2) (high t))=-39630*t^3-4836*t^2-216*t ∧
    6*(triple (320*t+2) (center t)-triple (320*t+2) (high t))=5510*t^3+954*t^2+10*t := by
  refine ⟨?_,?_,?_⟩
  · simp only [single,center,high]
    have eq := cost27 u
    simp only [interp] at eq
    have r0 := cost28 u
    simp only [interp] at r0
    have r1 := cost29 u
    simp only [interp] at r1
    have r2 := cost44 u
    simp only [interp] at r2
    have r3 := cost45 u
    simp only [interp] at r3
    linarith only [eq,r0,r1,r2,r3]
  · simp only [double,center,high]
    have eq := cost30 u
    simp only [interp] at eq
    have r0 := cost31 u
    simp only [interp] at r0
    have r1 := cost32 u
    simp only [interp] at r1
    have r2 := cost46 u
    simp only [interp] at r2
    have r3 := cost47 u
    simp only [interp] at r3
    have r4 := cost48 u
    simp only [interp] at r4
    linarith only [eq,r0,r1,r2,r3,r4]
  · simp only [triple,center,high]
    have eq := cost33 u
    simp only [interp] at eq
    have r0 := cost49 u
    simp only [interp] at r0
    linarith only [eq,r0]
noncomputable def q_high (t x : ℝ) := (-130820*t^3+1899*t^2+17*t)+(-39630*t^3-4836*t^2-216*t)*x+(5510*t^3+954*t^2+10*t)*x^2
theorem formula_high {t : ℤ} (u : 2≤t) (x : ℝ) :
    6*delta (320*t+2) (center t) (high t) x=q_high t x := by
  obtain ⟨p,q,r⟩ := gaps_high u
  have P := congrArg (fun k:ℤ => (k:ℝ)) p
  have Q := congrArg (fun k:ℤ => (k:ℝ)) q
  have R := congrArg (fun k:ℤ => (k:ℝ)) r
  push_cast at P Q R
  unfold delta fuel q_high
  linarith only [P,congrArg (fun z:ℝ=>z*x) Q,congrArg (fun z:ℝ=>z*x^2) R]
#print axioms formula_high

end Ladder
