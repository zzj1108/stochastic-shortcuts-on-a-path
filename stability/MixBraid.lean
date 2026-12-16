import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a b : ℝ}

theorem lowerMixBraid (o : admissible a b) :
    hRef (1/5) lowCut < braidC (1/5) lowCut a b := by
  obtain ⟨ha,hb,hc⟩:=o
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (214906489465672536212000000*a - 18551214316561525788000000*b - 32131294063866329414420171))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (10572910973811127874113124973794167871840000*b - 3052134523128897134508500377574514767005853))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (2026820856168726825908000000*a - 50294586466155732092000000*b - 339023599611117676047781539))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (280032599317487482486670281742103492539680000*b - 80838395664357749468024919038510214683618031))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (199718097474330536212000000*a + 16336917910200474212000000*b - 39553284042593082020420171))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (11070366582618549289396260046675447871840000*b - 3195737621177827452542958133823422118975853))
  have s6:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (1))
  simp only [lowCut,hRef,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms lowerMixBraid
end
end LimitPath
