import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S830
theorem test : ∀ i : Fin 34,
    let w := i.val
    let M := w*w+24*w
    5176+2*M+3*(M/10) < 25*323 ∨
    10352+2*M+7*(M/10) < 23*323+248*w := by decide +kernel
theorem bound (w g e L R T : Nat) (p : w ≤ 33) (q : R ≤ 2588)
    (a : T=g+2*e) (b : L+10*g ≤ w*w+24*w)
    (c : 25*e+g ≤ R+L) (d : 23*e+124*w ≤ 2*R+2*g+L) :
    T ≤ 322 ∧ R+T ≤ 2910 := by
  have v := test ⟨w,by omega⟩
  change 5176+2*(w*w+24*w)+3*((w*w+24*w)/10) < 25*323 ∨
    10352+2*(w*w+24*w)+7*((w*w+24*w)/10) < 23*323+248*w at v
  omega
#print axioms test
#print axioms bound
end S830
