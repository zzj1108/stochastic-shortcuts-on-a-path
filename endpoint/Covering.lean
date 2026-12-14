import CountBridge
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}

private theorem unitSearch (u v : ℕ) (hu : 0<u) (hj : 0<J)
    (e : Pell.norm u v=1) (l : J*(u+v)≤28*n) :
    ∃ u v : ℕ, 0<u ∧ Pell.norm u v=1 ∧ 4*n≤J*(u+v) ∧ J*(u+v)≤28*n := by
  by_cases b : 4*n≤J*(u+v)
  · exact ⟨u,v,hu,e,b,l⟩
  have d := Pell.step_norm (u,v)
  simp only [Pell.step] at d
  have up : J*(3*u+4*v+(2*u+3*v))≤28*n := by
    have a := Nat.mul_le_mul_left J (show 3*u+4*v+(2*u+3*v)≤7*(u+v) by omega)
    rw [←mul_assoc,mul_comm J 7,mul_assoc] at a;omega
  exact unitSearch (3*u+4*v) (2*u+3*v) (by omega) hj (by push_cast;exact d.trans e) up
termination_by 4*n-J*(u+v)
decreasing_by
  have := (Nat.mul_lt_mul_left hj).mpr (show u+v<3*u+4*v+(2*u+3*v) by omega)
  omega

private def oddNear (i : ℕ) : ℕ := 2*⌊R*i⌋₊+9
private theorem rounded (i : ℕ) : 7<(oddNear i:ℝ)-2*R*i ∧ (oddNear i:ℝ)-2*R*i≤9 := by
  have r : 0<R := by linarith [rb.1]
  unfold oddNear;push_cast
  constructor <;> linarith only [Nat.floor_le (show 0≤R*i by positivity),Nat.lt_floor_add_one (R*i)]

private theorem lossBound (i : ℕ) :
    ∃ h : ℕ, 0<h ∧ h≤7*i+10 ∧ Pell.norm (oddNear i) (2*i)=8*(h:ℤ)+1 := by
  let a := oddNear i
  have d : 7<(a:ℝ)-2*R*i ∧ (a:ℝ)-2*R*i≤9 := rounded i
  have hi := Nat.cast_nonneg (α:=ℝ) i
  have rp : 0≤R*i := mul_nonneg (by linarith [rb.1]) hi
  have e : ((a:ℝ)-2*R*i)*(a+2*R*i)=(a:ℝ)*a-2*(2*(i:ℝ)*(2*i)) := by
    linear_combination -4*(i:ℝ)^2*rsq
  have r : 7<(a:ℝ)+2*R*i := by linarith
  have t : (a:ℝ)+2*R*i≤6*i+9 := by linarith [mul_le_mul_of_nonneg_right rb.2.le hi]
  have lo : 49≤Pell.norm a (2*i) := by
    unfold Pell.norm
    have u : 49≤(a:ℝ)*a-2*(2*(i:ℝ)*(2*i)) := by
      rw [←e];exact (show (49:ℝ)=7*7 by norm_num).le.trans (mul_le_mul d.1.le r.le (by norm_num) (by linarith))
    exact_mod_cast u
  have up : Pell.norm a (2*i)≤56*(i:ℤ)+81 := by
    unfold Pell.norm
    have u : (a:ℝ)*a-2*(2*(i:ℝ)*(2*i))≤56*i+81 := by
      linarith only [e,hi,mul_le_mul d.2 t (show 0≤(a:ℝ)+2*R*i by linarith) (by norm_num)]
    exact_mod_cast u
  have res : Pell.norm a (2*i)%8=1 := by
    let f : ℤ := ⌊R*i⌋₊
    have q : (a:ℤ)=2*f+9 := by simp [a,oddNear,f]
    have w : f%2=0 ∨ f%2=1 := by omega
    unfold Pell.norm;rw [q]
    rcases w with g|g
    · rw [show 2*f+9=4*(f/2)+9 by omega]
      rw [show (4*(f/2)+9)*(4*(f/2)+9)-2*(2*(i:ℤ)*(2*i))=
        8*(2*(f/2)^2+9*(f/2)+10-i*i)+1 by ring];omega
    · rw [show 2*f+9=4*(f/2)+11 by omega]
      rw [show (4*(f/2)+11)*(4*(f/2)+11)-2*(2*(i:ℤ)*(2*i))=
        8*(2*(f/2)^2+11*(f/2)+15-i*i)+1 by ring];omega
  change ∃ h : ℕ, 0<h ∧ h≤7*i+10 ∧ Pell.norm a (2*i)=8*(h:ℤ)+1
  exact ⟨(Pell.norm a (2*i)/8).toNat,by omega,by omega,by omega⟩

private theorem locate {q r : ℕ} (p : 0<q) (a : q≤r) (b : r≤2*q) (l : 4*n≤J*q) :
    ∃ i : ℕ, 16*i≤J ∧ n<oddNear i*q+2*i*r ∧ oddNear i*q+2*i*r≤n+9*q := by
  let L := 2*R*q+2*r
  have qp : 0<(q:ℝ) := by exact_mod_cast p
  have small : 4*(q:ℝ)≤L := by
    unfold L;linarith only [show (q:ℝ)≤r by exact_mod_cast a,mul_le_mul_of_nonneg_right rb.1.le qp.le,qp]
  have big : L≤7*(q:ℝ) := by
    unfold L;linarith only [show (r:ℝ)≤2*q by exact_mod_cast b,mul_le_mul_of_nonneg_right rb.2.le qp.le]
  have lp : 0<L := by linarith
  let i := ⌊(n:ℝ)/L⌋₊
  have lo : (i:ℝ)*L≤n := (le_div_iff₀ lp).mp (Nat.floor_le (by positivity))
  have up : (n:ℝ)<(i+1:ℝ)*L := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  have sz : (16:ℝ)*i≤J := by
    apply le_of_mul_le_mul_right _ qp
    linarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) i),lo,
      show 4*(n:ℝ)≤J*q by exact_mod_cast l]
  have f := mul_lt_mul_of_pos_right (rounded i).1 qp
  have g := mul_le_mul_of_nonneg_right (rounded i).2 qp.le
  unfold L at big lo up
  refine ⟨i,by exact_mod_cast sz,?_⟩
  exact_mod_cast (show (n:ℝ)<oddNear i*q+2*(i:ℝ)*r ∧
    (oddNear i:ℝ)*q+2*(i:ℝ)*r≤n+9*(q:ℝ) by constructor <;> linarith only [lo,up,f,g,big])

theorem largeCover (hj : 20≤J) (l : T J<(n:ℝ)) :
    ∃ m : ℕ, n<m ∧ J*(m-n)≤252*n ∧ visitsAt (K*J) m := by
  have g := (above (by omega) l).2.1
  have r : J≤n := (Nat.le_mul_of_pos_left J (show 0<bound by have := boundNat;omega)).trans g
  obtain ⟨u,v,p,d,lo,hi⟩ := unitSearch (n:=n) (J:=J) 1 0 (by decide) (by omega)
    (by decide) (by simp;omega)
  obtain ⟨i,t,q,b⟩ := locate (by omega) (show u+v≤u+2*v by omega) (by omega) lo
  obtain ⟨h,hp,hb,he⟩ := lossBound i
  let m := oddNear i*(u+v)+2*i*(u+2*v)
  have nm : n<m := q
  have gap : J*(m-n)≤252*n := by
    have a : m-n≤9*(u+v) := by unfold m;omega
    have k := Nat.mul_le_mul_left J a
    rw [←mul_assoc,mul_comm J 9,mul_assoc] at k;omega
  refine ⟨m,nm,gap,?_⟩
  let z : ℤ := oddNear i*(u:ℤ)+4*(i:ℤ)*v
  let w : ℤ := oddNear i*(v:ℤ)+2*(i:ℤ)*u
  have zw : Hit m h .C z w := by
    have ap : 0<(oddNear i:ℤ) := by unfold oddNear;omega
    refine ⟨hp,by unfold z;positivity,by unfold w;positivity,?_,?_⟩
    · unfold m z w;push_cast;rw [show Row.C.lag=0 by rfl];ring
    · rw [show Row.C.N h=8*(h:ℤ)+1 by rfl,←he,←mul_one (Pell.norm (oddNear i) _),←d]
      unfold z w Pell.norm;ring
  have hj' : h<J := by omega
  have e := close_back zw ((Nat.mul_le_mul_left bound hj'.le).trans (g.trans nm.le))
  rw [realVisit ((above (by omega) l).1.trans nm.le)]
  have hh : (h:ℝ)+1≤J := by exact_mod_cast hj'
  linarith only [(abs_lt.mp e.err.2.1).2,scale.1,mul_le_mul_of_nonneg_left hh (show 0≤K by linarith [scale.1])]

#print axioms largeCover
end Ends
