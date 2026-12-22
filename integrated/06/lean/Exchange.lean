import Coclique
set_option autoImplicit false
namespace Exchange
open Paths Study561 Coclique
variable {V : Type} [DecidableEq V] {G : Graph V} {s t : V → Int}
def extra (s t : V → Int) (x : V) := if s x=1 then 0 else t x

theorem free (g : Free G t) (s : V → Int) : Free G (extra s t) where
  bit := fun x => by unfold extra;split;exact Or.inl rfl;exact g.bit x
  edge := fun x y h k => by
    apply g.edge x y
    · unfold extra at h; split at h <;> omega
    · unfold extra at k; split at k <;> omega

theorem same (f : Free G s) (x : V) (hx : s x=1) (t : V → Int) :
    A G (extra s t) x = A G t x := by
  have eq (y : V) : G.a x y * extra s t y = G.a x y * t y := by
    unfold extra;split
    · next hy => rw [f.edge x y hx hy,Int.zero_mul,Int.zero_mul]
    · rfl
  simp only [A,eq]

theorem first (f : Free G s) (g : Free G t) (a : S G.vs s=400)
    (b : S G.vs t=400) :
    let m := S G.vs (extra s t)
    0 ≤ m*(m-57) ∧ 0 ≤ (m-57)*(m-100) := by
  let c := extra s t
  let u := A G c
  have e (x : V) :
      56*(s x-t x+c x) ≤ u x*u x-u x ∧
      2*s x+40*(s x-t x+c x)+2*c x ≤ u x*u x-3*u x+2 := by
    rcases f.bit x with h|h
    · have ck : c x=t x := by simp [c,extra,h]
      rcases g.bit x with p|p
      · have q := nonneg (u x) (u x-1) (Or.inr (by omega))
        have w := nonneg (u x-1) (u x-2) (Or.inr (by omega))
        simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_comm (u x) 2] at q w
        omega
      · have q : u x=0 := vanishes (free g s) x (ck.trans p)
        rw [q];omega
    · have ck : c x=0 := by simp [c,extra,h]
      have q : u x=8-8*t x := (same f x h t).trans (equitable g b x)
      rcases g.bit x with p|p
      · have : u x=8 := by omega
        rw [this];omega
      · have : u x=0 := by omega
        rw [this];omega
  have l := mono G.vs (fun x => (e x).1)
  have r := mono G.vs (fun x => (e x).2)
  have M : S G.vs (fun x => u x * u x)=56*S G.vs c+S G.vs c*S G.vs c :=
    moment (free g s)
  have T : S G.vs u=57*S G.vs c := totalA G c
  simp only [scale,add,sub,fixed,G.size,M,T,a,b] at l r
  change 0 ≤ S G.vs c * (S G.vs c-57) ∧ 0 ≤ (S G.vs c-57)*(S G.vs c-100)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (S G.vs c) 57,Int.mul_comm (S G.vs c) 100]
  omega

theorem gap (f : Free G s) (g : Free G t) (a : S G.vs s=400)
    (b : S G.vs t=400) (h : 0<S G.vs (extra s t)) :
    S G.vs (extra s t)=57 ∨ 100≤S G.vs (extra s t) := by
  let m := S G.vs (extra s t)
  obtain ⟨l,r⟩ := first f g a b
  by_cases k : m < 57
  · have := Int.mul_neg_of_pos_of_neg h (show m-57<0 by omega)
    exact False.elim ((Int.not_lt.mpr l) this)
  by_cases w : m=57
  · exact Or.inl w
  by_cases j : 100≤m
  · exact Or.inr j
  have := Int.mul_neg_of_pos_of_neg (show 0<m-57 by omega) (show m-100<0 by omega)
  exact False.elim ((Int.not_lt.mpr r) this)

#print axioms same
#print axioms first
#print axioms gap
end Exchange
