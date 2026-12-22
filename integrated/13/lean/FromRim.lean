import Main
open Paths Study561 Study563 Study566 Study567 Study574 Study580
set_option autoImplicit false
namespace FromRim
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}

-- Each core point has two neighbours on the core.  Rim vertices have
-- exactly one core neighbour.  All remaining vertices are far.
structure LocalData (G : Graph V) (z : V → Zone) : Prop where
  size : S G.vs (C z) = 5
  near : ∀ x, A G (C z) x = 2*C z x + five (fun i => W z i x)
  balanced : ∀ x, z x = .core → ∀ i, A G (W z i) x = 11
  preserve : ∀ x j, z x = .rim j → ∀ i, i ≠ j → A G (W z i) x = 0
  mono : ∀ x j, z x = .block j → A G (W z j) x = 5
  mixed : ∀ x, z x = .mixed → ∀ i, A G (W z i) x ≠ 5

def residual (G : Graph V) (z : V → Zone) (i : I) (x : V) :=
  if z x = .mixed then A G (W z i) x else 0

theorem cases5 : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide

theorem perColor (H : LocalData G z) (i : I) : S G.vs (W z i) = 55 := by
  have t := pairing G (C z) (W z i)
  have e (x : V) : C z x * A G (W z i) x = 11 * C z x := by
    by_cases h : z x = .core
    · rw [H.balanced x h]; exact Int.mul_comm _ _
    · simp [C,ind,h]
  have b (x : V) : W z i x * A G (C z) x = W z i x := by
    by_cases h : z x = .rim i
    · rw [H.near]
      have j : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := cases5 i
      rcases j with rfl|rfl|rfl|rfl|rfl <;> simp [C,W,ind,h,five] <;> decide
    · simp [W,ind,h]
  unfold dot at t
  simp only [e,b,scale,H.size] at t
  exact t.symm

theorem total (H : LocalData G z) (x : V) :
    five (fun i => A G (W z i) x) = 56*C z x + 5 - 3*A G (C z) x := by
  have t := linearWalk G (C z) x
  have e := congrArg (fun f => A G f x) (funext H.near)
  simp only [five,plusA,timesA] at e
  rw [H.size] at t
  simp only [five]
  omega

theorem bounds (r : I → Int) (a : ∀ i, 0 ≤ r i) (i : I) : r i ≤ five r := by
  have h0:=a 0; have h1:=a 1; have h2:=a 2; have h3:=a 3; have h4:=a 4
  have j : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := cases5 i
  unfold five
  rcases j with rfl|rfl|rfl|rfl|rfl <;> omega

theorem single (r : I → Int) (j : I) (zero : ∀ i, i ≠ j → r i = 0) : five r = r j := by
  have a (i : I) : r i = if i=j then r j else 0 := by
    split
    · next e => rw [e]
    · next e => exact zero i e
  unfold five
  rw [a 0,a 1,a 2,a 3,a 4]
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := cases5 j
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp

theorem other (r : I → Int) (a : ∀ i, 0 ≤ r i) (j : I) (h : r j = five r)
    (i : I) (ne : i ≠ j) : r i = 0 := by
  have h0:=a 0; have h1:=a 1; have h2:=a 2; have h3:=a 3; have h4:=a 4
  have p : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := cases5 i
  have q : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := cases5 j
  unfold five at h
  rcases p with rfl|rfl|rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | omega

theorem nonneg (G : Graph V) (z : V → Zone) (x : V) (i : I) : 0 ≤ A G (W z i) x := by
  have h (y : V) : (0:Int) ≤ G.a x y * W z i y := by
    unfold W ind
    rcases G.bit x y with e|e <;> rw [e] <;> split <;> decide
  have t := Paths.mono G.vs (f:=fun _ => 0) (g:=fun y => G.a x y * W z i y) h
  rw [fixed,Int.mul_zero] at t
  exact t

theorem build (H : LocalData G z) : Loose G z (residual G z) := by
  refine ⟨H.size,perColor H,?_,?_,?_,?_⟩
  · intro i x
    have t := total H x
    rw [H.near] at t
    cases e : z x with
    | core => rw [H.balanced x e]; simp [C,W,P,ind,residual,e]
    | rim j =>
      rw [single (fun k => A G (W z k) x) j (H.preserve x j e)] at t
      by_cases b : i=j
      · subst i
        have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := cases5 j
        rcases v with rfl|rfl|rfl|rfl|rfl <;> simp [W,C,P,ind,e,residual,five] at t ⊢ <;> omega
      · rw [H.preserve x j e i b]
        simp [C,W,P,ind,e,residual,Ne.symm b]
    | block j =>
      have m := H.mono x j e
      simp [C,W,ind,e,five] at t
      by_cases b : i=j
      · subst i; rw [m];simp [C,W,P,ind,e,residual]
      · have o := other (fun k => A G (W z k) x) (nonneg G z x) j (m.trans t.symm) i b
        change A G (W z i) x = 0 at o
        rw [o];simp [C,W,P,ind,e,residual,Ne.symm b]
    | mixed => simp [C,W,P,ind,e,residual]
  · intro i x
    unfold residual
    split
    · next e =>
      have t := total H x
      rw [H.near] at t
      simp [C,W,ind,e,five] at t
      have b := bounds (fun j => A G (W z j) x) (nonneg G z x) i
      simp only [five,W] at b
      have m := H.mixed x e i
      have cap : A G (W z i) x ≤ 5 := by
        change A G (ind z (.rim i)) x ≤ 5
        omega
      exact ⟨nonneg G z x i,by omega⟩
    · decide
  · intro i x e; simp [residual,e]
  · intro x
    by_cases e : z x = .mixed
    · have t := total H x
      rw [H.near] at t
      simpa [residual,C,W,Q,ind,e,five] using t
    · simp [residual,Q,ind,e,five]

theorem from_rim (H : LocalData G z) (h : 545≤M G z) :
    M G z=550 ∧ S G.vs (Q z)=2420 ∧ (∀ i x, residual G z i x=Q z x) ∧
    ∀ i j, S G.vs (P z i)=110 ∧ E G z i=E G z j ∧ E G z i≤28 ∧ E G z i%2=0 :=
  threshold (build H) h

#print axioms perColor
#print axioms total
#print axioms build
#print axioms from_rim
end FromRim
