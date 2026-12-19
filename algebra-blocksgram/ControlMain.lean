import FacesMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
theorem row105 (h : Moore G 57) (d : dist S T = 57) (e : dist S R = 105) :
    (dist T R = 147 ∧ cross S T R = 1 ∧ cross T S R = 43) ∨
    (dist T R = 57 ∧ cross S T R = 49 ∧ cross T S R = 1) := by
  obtain ⟨l,a,b,c⟩ := census h R d
  by_cases t9 : cross S T R = 9
  · have u := slope77 h R d 1
    rw [t9,show cross T S R = 36 by omega] at u
    norm_num at u
  by_cases t17 : cross S T R = 17
  · have u := slope77 h R d 2
    rw [t17,show cross T S R = 29 by omega] at u
    norm_num at u
  by_cases t25 : cross S T R = 25
  · have u := slope77 h R d 3
    rw [t25,show cross T S R = 22 by omega] at u
    norm_num at u
  by_cases t33 : cross S T R = 33
  · have u := slope77 h R d 3
    rw [t33,show cross T S R = 15 by omega] at u
    norm_num at u
  by_cases t41 : cross S T R = 41
  · have u := slope77 h R d 4
    rw [t41,show cross T S R = 8 by omega] at u
    norm_num at u
  omega
#print axioms row105
theorem row147 (h : Moore G 57) (d : dist S T = 57) (e : dist S R = 147) :
    (dist T R = 180 ∧ cross S T R = 3 ∧ cross T S R = 36) ∨
    (dist T R = 105 ∧ cross S T R = 43 ∧ cross T S R = 1) := by
  obtain ⟨l,a,b,c⟩ := census h R d
  by_cases t11 : cross S T R = 11
  · have u := slope77 h R d 1
    rw [t11,show cross T S R = 29 by omega] at u
    norm_num at u
  by_cases t19 : cross S T R = 19
  · have u := slope77 h R d 2
    rw [t19,show cross T S R = 22 by omega] at u
    norm_num at u
  by_cases t27 : cross S T R = 27
  · have u := slope77 h R d 3
    rw [t27,show cross T S R = 15 by omega] at u
    norm_num at u
  by_cases t35 : cross S T R = 35
  · have u := slope77 h R d 4
    rw [t35,show cross T S R = 8 by omega] at u
    norm_num at u
  omega
#print axioms row147
theorem row180 (h : Moore G 57) (d : dist S T = 57) (e : dist S R = 180) :
    (dist T R = 207 ∧ cross S T R = 4 ∧ cross T S R = 31) ∨
    (dist T R = 147 ∧ cross S T R = 36 ∧ cross T S R = 3) := by
  obtain ⟨l,a,b,c⟩ := census h R d
  by_cases t12 : cross S T R = 12
  · have u := slope77 h R d 2
    rw [t12,show cross T S R = 24 by omega] at u
    norm_num at u
  by_cases t20 : cross S T R = 20
  · have u := slope77 h R d 2
    rw [t20,show cross T S R = 17 by omega] at u
    norm_num at u
  by_cases t28 : cross S T R = 28
  · have u := slope77 h R d 3
    rw [t28,show cross T S R = 10 by omega] at u
    norm_num at u
  omega
#print axioms row180
theorem row207 (h : Moore G 57) (d : dist S T = 57) (e : dist S R = 207) :
    (dist T R = 180 ∧ cross S T R = 31 ∧ cross T S R = 4) := by
  obtain ⟨l,a,b,c⟩ := census h R d
  by_cases t7 : cross S T R = 7
  · have u := slope77 h R d 1
    rw [t7,show cross T S R = 25 by omega] at u
    norm_num at u
  by_cases t15 : cross S T R = 15
  · have u := slope77 h R d 2
    rw [t15,show cross T S R = 18 by omega] at u
    norm_num at u
  by_cases t23 : cross S T R = 23
  · have u := slope77 h R d 3
    rw [t23,show cross T S R = 11 by omega] at u
    norm_num at u
  omega
#print axioms row207

end Shortcuts.Horizon.Trade
