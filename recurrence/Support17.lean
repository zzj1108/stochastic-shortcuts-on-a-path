import Shape17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {x a k w : ℝ}
theorem supportT17 (u : x≤1) (n : a≤1/5)
    (e : k*a-tails17 a+4*(2*a-2*a^2-k)^2≤w) : k*x-w≤tails17 x := by
  have q:=mul_nonneg (show 0≤1-4*a/3-2*x/3-1/16 by linarith) (sq_nonneg (x-a))
  unfold tails17 at *
  linarith only [q,e,sq_nonneg (x-a+8*(2*a-2*a^2-k))]

theorem supportM17 (u : x≤1) (n : a≤7/16)
    (e : k*a-gap17 a+8*(a-3*a^2/4-k)^2≤w) : k*x-w≤gap17 x := by
  have q:=mul_nonneg (show 0≤1/2-a/2-x/4-1/32 by linarith) (sq_nonneg (x-a))
  unfold gap17 at *
  linarith only [q,e,sq_nonneg (x-a+16*(a-3*a^2/4-k))]

theorem outer17 (u : x≤1) :
    14688/10^5*x-5692/10^6≤tails17 x ∧
    2573/10^4*x-18347/10^6≤tails17 x ∧
    288/1000*x-23349/10^6≤tails17 x := by
  exact ⟨supportT17 (a:=7981/10^5) u (by norm_num) (by norm_num [tails17]),
    supportT17 (a:=15165/10^5) u (by norm_num) (by norm_num [tails17]),
    supportT17 (a:=17442/10^5) u (by norm_num) (by norm_num [tails17])⟩

theorem inner17 (u : x≤1) :
    14688/10^5*x-11750/10^6≤gap17 x ∧
    2573/10^4*x-39525/10^6≤gap17 x ∧
    288/1000*x-51283/10^6≤gap17 x := by
  exact ⟨supportM17 (a:=16806/10^5) u (by norm_num) (by norm_num [gap17]),
    supportM17 (a:=34827/10^5) u (by norm_num) (by norm_num [gap17]),
    supportM17 (a:=42081/10^5) u (by norm_num) (by norm_num [gap17])⟩

theorem six17 {a b c d e f : ℝ} (l : 0≤a) (i : a≤b) (j : b≤c) (h : c≤d)
    (m : d≤e) (n : e≤f) (r : f≤1) :
    7674/10^5≤tails17 a+gap17 (b-a)+gap17 (c-b)+gap17 (d-c)+gap17 (e-d)+
      gap17 (f-e)+tails17 (1-f) := by
  linarith only [(outer17 (show a≤1 by linarith)).1,(outer17 (show 1-f≤1 by linarith)).1,
    (inner17 (show b-a≤1 by linarith)).1,(inner17 (show c-b≤1 by linarith)).1,
    (inner17 (show d-c≤1 by linarith)).1,(inner17 (show e-d≤1 by linarith)).1,
    (inner17 (show f-e≤1 by linarith)).1]

#print axioms six17
end
end LimitPath
