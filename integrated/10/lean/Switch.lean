import Std
set_option autoImplicit false
namespace Gauge
variable {X : Type}
def tri (b : X → X → Bool) (x y z : X) := (b x y ^^ b y z) ^^ b z x
def shift (b : X → X → Bool) (d : X → Bool) (x y : X) := (b x y ^^ d x) ^^ d y

theorem preserve (b : X → X → Bool) (d : X → Bool) (x y z : X) :
    tri (shift b d) x y z = tri b x y z := by
  unfold tri shift
  cases d x <;> cases d y <;> cases d z <;> simp

theorem solve (b c : X → X → Bool) (r : X) (s : ∀ x, b x r=b r x)
    (t : ∀ x, c x r=c r x)
    (h : ∀ x y, tri b r x y=tri c r x y) :
    c=shift b (fun x => b r x ^^ c r x) := by
  funext x y
  have w := h x y
  unfold tri at w
  rw [s y,t y] at w
  unfold shift
  change c x y=((b x y ^^ (b r x ^^ c r x)) ^^ (b r y ^^ c r y))
  generalize b r x = i, c r x = j, b x y = k, c x y = l, b r y = u, c r y = v at w ⊢
  cases i <;> cases j <;> cases k <;> cases l <;> cases u <;> cases v <;> first | rfl | simp at w

#print axioms preserve
#print axioms solve
end Gauge
