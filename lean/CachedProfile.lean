import CacheCheck
import AppendixSpec
set_option autoImplicit false
namespace Shortcuts.Cert
theorem witnessed_profile {n W S T : Nat} (e f : Chord n) (he:legalSingle e) (hf:legalSingle f)
    (hn:n≤60) (hw:total (@pathDist n)=W)
    (s:value n (raw e)+value n (raw f)=S) (t:jointPacked (metric n (raw e)) W (raw f)=T) :
    profile e f=⟨S,T⟩ := by
  rw [value_eq _ he,value_eq _ hf,←singles] at s
  rw [jointPacked_ok _ _ hn f.1.isLt f.2.isLt,joint_eq _ _ _] at t;rotate_left
  · exact hw.symm
  cases eq:profile e f with
  | mk u v => rw [eq] at s t;change u=S at s;change v=T at t;rw [s,t]
end Shortcuts.Cert
