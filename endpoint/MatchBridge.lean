import FrameBridge
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PathLaw
open Shortcuts
namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)

def raw (i u : ℤ) :=
  let k := (f.k:ℤ)+f.s*i
  pot n k + 2*k - (if k%2=0 then 0 else 3*(2*(n:ℤ)-k-1)) - 6*(k-1)*u*u

theorem raw_eq (e : Chord n) (he : legalSingle e) :
    24*(chordGain e:ℤ)=f.raw (f.idx e) |imbalance e| := by
  have a := gain_remainder e.1 e.2 he
  change 24*(chordGain e:ℤ)+6*((span e:ℤ)-1)*imbalance e*imbalance e-pot n (span e) =
    2*(span e:ℤ)-(if span e%2=0 then 0 else 3*(2*(n:ℤ)-span e-1)) at a
  unfold raw
  rw [← (f.basic e he).2.2]
  have eq : ((span e:ℤ)%2=0) ↔ span e%2=0 := by omega
  dsimp only
  simp only [eq]
  have hh : |imbalance e| * |imbalance e|=imbalance e*imbalance e := by
    rw [←sq,sq_abs,sq]
  rw [mul_assoc (6*((span e:ℤ)-1)) _ _,hh,←mul_assoc]
  linarith only [a]

def topValue (z : Key) :=
  if z=qe then f.raw 0 0 + f.raw 1 1
  else if z=ee then f.raw 1 1 + f.raw 1 1 else f.raw 0 0 + f.raw 2 0

private theorem normalizeTop (i u j v : ℤ) (a : i%2=u%2) (b : j%2=v%2)
    {z : Key} (k : key i u j v=z) (hz : z=qe ∨ z=ee ∨ z=qr) :
    f.raw i |u| + f.raw j |v|=f.topValue z := by
  rcases hz with rfl|rfl|rfl
  · simp only [key,qe,Key.mk.injEq] at k
    obtain ⟨m,aa,bb,cc⟩ := k
    have ij : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
      rw [abs_eq_max_neg] at aa;omega
    have gu : -1≤u ∧ u≤1 := by
      have z := abs_le.mp bb.le;have w := abs_le.mp cc.le;omega
    have gv : -1≤v ∧ v≤1 := by
      have z := abs_le.mp bb.le;have w := abs_le.mp cc.le;omega
    have e (x : ℤ) (g : -1≤x ∧ x≤1) (h : (0:ℤ)%2=x%2) : |x|=0 := by
      have : x=0 := by omega
      rw [this,abs_zero]
    have o (x : ℤ) (g : -1≤x ∧ x≤1) (h : (1:ℤ)%2=x%2) : |x|=1 := by
      have : x=1 ∨ x= -1 := by omega
      rcases this with rfl|rfl <;> norm_num
    unfold topValue;rw [if_pos rfl]
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [e _ gu a,o _ gv b]
    · rw [o _ gu a,e _ gv b,add_comm]
  · simp only [key,ee,Key.mk.injEq,abs_eq_zero] at k
    obtain ⟨m,aa,bb,cc⟩ := k
    have ij : i=1 ∧ j=1 := by omega
    have mag : |u|=1 ∧ |v|=1 := by
      rw [abs_eq_max_neg] at bb
      have alt : (u=1 ∧ v= -1) ∨ (u= -1 ∧ v=1) := by omega
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
    unfold topValue
    rw [if_neg (by decide : ee≠qe),if_pos rfl,ij.1,ij.2,mag.1,mag.2]
  · simp only [key,qr,Key.mk.injEq,abs_eq_zero] at k
    obtain ⟨m,aa,bb,cc⟩ := k
    have ij : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) := by
      rw [abs_eq_max_neg] at aa;omega
    have mag : u=0 ∧ v=0 := by omega
    unfold topValue
    rw [if_neg (by decide : qr≠qe),if_neg (by decide : qr≠ee),mag.1,mag.2,abs_zero]
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact add_comm _ _

theorem top_eq {r : Branch} (hr : r∈table) (e d : Chord n) (v : valid e d=true)
    (hz : f.tag e d=r.init) :
    24*((profile e d).solo:ℤ)=f.topValue r.init := by
  have h : r.init=qe ∨ r.init=ee ∨ r.init=qr := by
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨a,b,_⟩ := (valid_iff ..).mp v
  rw [singles,Int.natCast_add,mul_add,f.raw_eq e a,f.raw_eq d b]
  exact f.normalizeTop _ _ _ _ (f.basic e a).1 (f.basic d b).1 hz h
end Frame
end PathLaw
