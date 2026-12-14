import Block
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Block
open Path Shortcuts
variable {n r : ℕ} {e f g : Chord n} {p : ℝ}

theorem perm {es fs : Net n} (h : ∀ a, a∈es ↔ a∈fs) : saving es=saving fs :=
  le_antisymm (mono fun a u=>(h a).mp u) (mono fun a u=>(h a).mpr u)

theorem first_two (e f g : Chord n) : triple e f g=triple f e g := by
  have s : saving [e,f]=saving [f,e] := perm (by simp [or_comm])
  have t : saving [e,f,g]=saving [f,e,g] := perm (by simp [or_left_comm])
  unfold triple;rw [s,t];congr 1 <;> omega

theorem last_two (e f g : Chord n) : triple e f g=triple e g f := by
  have s : saving [f,g]=saving [g,f] := perm (by simp [or_comm])
  have t : saving [e,f,g]=saving [e,g,f] := perm (by simp [or_comm])
  unfold triple;rw [s,t];congr 1 <;> omega

theorem better {v w : Profile} (a : v.s<w.s) (b : v.t<w.t) (c : v.u<w.u)
    (hp : 0<p) (l : p<1) : v.gain p<w.gain p := by
  have q : 0<1-p := sub_pos.mpr l
  unfold Profile.gain
  exact add_lt_add (add_lt_add
    (mul_lt_mul_of_pos_left (by exact_mod_cast a) (by positivity))
    (mul_lt_mul_of_pos_left (by exact_mod_cast b) (by positivity)))
    (mul_lt_mul_of_pos_left (by exact_mod_cast c) (by positivity))

theorem span (v : legal e f g) (b : Best (feasible n) (triple e f g) p)
    (hp : 0<p) (l : p<1) (h : 30*r≤n) : r^3≤pairs n*excess e := by
  by_contra! bad
  have hr : 0<r := by
    by_contra! z
    rw [show r=0 by omega] at bad;norm_num at bad
  obtain ⟨s,k,u,w⟩ := vacant f g h
  let t := chord s r k hr
  have diff (a : Chord n) (d : clear s r a) : t≠a := by
    intro eq
    rw [←eq] at d
    have a' := d.2
    simp only [t,chord,outside] at a';omega
  have real : feasible n (triple t f g) :=
    ⟨t,f,g,⟨by simp only [t,chord,admissible];omega,v.2.1,v.2.2.1,diff _ u,
      v.2.2.2.2.1,diff _ w⟩,rfl⟩
  have inc (es : Net n) (z : ∀ a∈es, clear s r a) : saving (e::es)<saving (t::es) :=
    (small es e v.1).trans_lt ((Nat.add_lt_add_left bad _).trans_le (large es z k hr))
  have a := inc [] (by simp)
  have d := inc [f] (by simp [u])
  have j := inc [g] (by simp [w])
  have m := inc [f,g] (by simp [u,w])
  apply (not_lt.mpr (b.2 (triple t f g) real))
  exact better (by simp only [triple];omega) (by simp only [triple];omega) m hp l

theorem all_spans (v : legal e f g) (b : Best (feasible n) (triple e f g) p)
    (hp : 0<p) (l : p<1) (h : 30*r≤n) :
    r^3≤pairs n*excess e ∧ r^3≤pairs n*excess f ∧ r^3≤pairs n*excess g := by
  obtain ⟨a,d,c,x,y,z⟩ := v
  have q := span ⟨a,d,c,x,y,z⟩ b hp l h
  rw [first_two] at b
  have t := span ⟨d,a,c,x.symm,z,y⟩ b hp l h
  rw [first_two,last_two,first_two] at b
  exact ⟨q,t,span ⟨c,a,d,z.symm,x,y.symm⟩ b hp l h⟩

theorem linear_span (v : legal e f g) (b : Best (feasible n) (triple e f g) p)
    (hp : 0<p) (l : p<1) (h : 30≤n) : n<108000*excess e := by
  let k := n/30
  have a : 0<k := by unfold k;omega
  have z : n<60*k := by unfold k;omega
  have t := span (r:=k) v b hp l (by unfold k;omega)
  have u : pairs n≤1800*k^2 := by
    nlinarith only [pairs_count n,Nat.pow_le_pow_left z.le 2]
  have s : k≤1800*excess e := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos a 2)
    calc
      k^2*k = k^3 := by ring
      _ ≤ pairs n*excess e := t
      _ ≤ 1800*k^2*excess e := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  omega

#print axioms all_spans
#print axioms linear_span
end Block
end Reentry
