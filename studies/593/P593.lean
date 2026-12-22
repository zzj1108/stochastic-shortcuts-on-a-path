import P592
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S593
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}
open S587 Strength
theorem restore (L : Loose G z f) (h : 536≤M G z) : Painted G z := by
  have a : D G z≤14 := by simp only [D,delta,M,five] at *;omega
  obtain ⟨i,q⟩ := S592.existsFull L a
  exact S590.anchor L i q a

theorem from536 (L : FromRim.LocalData G z) (h : 536≤M G z) :
    M G z=550 ∧ S G.vs (Q z)=2420 ∧ (∀ i x, FromRim.residual G z i x=Q z x) ∧
    ∀ i j, S G.vs (P z i)=110 ∧ E G z i=E G z j ∧ E G z i≤28 ∧ E G z i%2=0 := by
  have T := restore (FromRim.build L) h
  have r (i : I) := (sizes T i).1
  exact FromRim.from_rim L (by simp only [M,five,r];decide)

theorem dichotomy (L : FromRim.LocalData G z) :
    M G z≤535 ∨ M G z=550 := by
  by_cases a : 536≤M G z
  · exact Or.inr (from536 L a).1
  · exact Or.inl (by omega)
#print axioms restore
#print axioms from536
#print axioms dichotomy
end S593
