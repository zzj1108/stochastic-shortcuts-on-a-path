import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a b : ℝ}

theorem lowerEndBraid (o : admissible a b) :
    hRef (1/5) (1/5) < braidC (1/5) (1/5) a b := by
  obtain ⟨ha,hb,hc⟩:=o
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (3144750125000*a - 263455625000*b - 478031761597))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1880850341877884000000*b - 534994989835869489653))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (9895187875000*a - 220054375000*b - 1677367472291))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (967209474979468000000*b - 275116109569239454081))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (2941625125000*a + 252169375000*b - 588980386597))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (1948311033377884000000*b - 554183654493556364653))
  have s6:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (1))
  simp only [hRef,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms lowerEndBraid
end
end LimitPath
