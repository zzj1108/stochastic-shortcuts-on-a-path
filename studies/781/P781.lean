import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S781
theorem stable {α : Type} (T : α → α) (o : α) (a : T o=o)
    (h : ∀ x, T (T (T x))=T x) (x : α) (e : T (T x)=o) :
    T x=o := by rw [← h x,e,a]
theorem step {α : Type} (T : α → α) (o : α) (a : T o=o)
    (h : ∀ x, T (T (T x))=T x) (x : α) : T (T x)=o ↔ T x=o :=
  ⟨stable T o a h x,fun p => by rw [p,a]⟩
#print axioms stable
#print axioms step
end S781
