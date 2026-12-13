import LargeExamples
import SmallCheck
set_option autoImplicit false
namespace Shortcuts
open Cert

/-- Exact smallest margin, expressed additively so natural subtraction never truncates. -/
structure ExactMargin {n : Nat} (q : Chord n) (M J R : Nat) : Prop where
  lower : ∀ e : Chord n, legalSingle e → special q.1.val q.2.val e.1.val e.2.val=false →
    J*(chordGain e+1)+(n*(n-1)/2)*(moveCost e q+1)+R≤J*M
  attained : ∃ e : Chord n, legalSingle e ∧ special q.1.val q.2.val e.1.val e.2.val=false ∧
    J*(chordGain e+1)+(n*(n-1)/2)*(moveCost e q+1)+R=J*M

theorem minimum212 : ExactMargin ((43,168) : Chord 212) 648520 792 2788 := by
  constructor
  · intro e leg ord
    exact checked cert212 _ e rfl rfl leg ord
  · let e : Chord 212 := (42,168)
    have leg : legalSingle e := by change 42+1<168;decide
    refine ⟨e,leg,by decide,?_⟩
    rw [←value_eq e leg]
    decide +kernel

theorem minimum1226 : ExactMargin ((253,972) : Chord 1226) 126905782 26670 8019340 := by
  constructor
  · intro e leg ord
    exact checked cert1226 _ e rfl rfl leg ord
  · let e : Chord 1226 := (252,972)
    have leg : legalSingle e := by change 252+1<972;decide
    refine ⟨e,leg,by decide,?_⟩
    rw [←value_eq e leg]
    decide +kernel

theorem five_point_values :
    chordGain ((19,79) : Chord 100)=66975 ∧ chordGain ((20,79) : Chord 100)=66990 := by
  rw [←value_eq _ (by change 19+1<79;decide),←value_eq _ (by change 20+1<79;decide)]
  decide +kernel
#print axioms minimum212
#print axioms minimum1226
#print axioms five_point_values
end Shortcuts
