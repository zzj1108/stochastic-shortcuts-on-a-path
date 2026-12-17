import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem lowerMarkHub (o : Ordered4 a x y z) :
    fence rightMark+1/5000000 < starC false rightMark rightMark a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 20097/100000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (342309/500000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (196629/250000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (429289/500000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 7557/15625))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 292773/500000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 82201/125000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 50949/500000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 4349/25000))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 36031/500000))
    have s10:=sq_nonneg (1878949995704747000000*a - 249705000000000000000*x + 62364637987500000000*y + 89347905911583000000*z - 332421727823029290891)
    have s11:=sq_nonneg (158792736746960546794703704917000000*x - 46791359978874057398544287500000000*y - 25668560340042571504606028415000000*z - 49871866386595811245253490818755709)
    have s12:=sq_nonneg (42823851213954052526996409753127069930000000*y - 28482747150637383375916735382115120522000000*z - 9227032809967751132571886670510920702881541)
    have s13:=sq_nonneg (404822661471993765726726609328231743274081797747289000000*z - 347572122155849358100401610094602920116014676642693700323)
    simp only [rightMark,fence,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 20097/100000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (342309/500000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (196629/250000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (429289/500000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 7557/15625))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 292773/500000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 82201/125000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 50949/500000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 4349/25000))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 36031/500000))
    have s10:=sq_nonneg (155629455454747000000*a - 15330000000000000000*x + 62364637987500000000*y + 89347905911583000000*z - 146543342598986790891)
    have s11:=sq_nonneg (81147869774486915011562083501000000*x - 20072153143335630047195362500000000*y - 13164086034483121586434303995000000*z - 28465863305271958012563570243767127)
    have s12:=sq_nonneg (9272904823123039579244106529158488947970000000*y - 2571594431497113051079355507974151688138000000*z - 5085381898055981572893247771640869029348231189)
    have s13:=sq_nonneg (4749152936742326152519644607770800522360986541532906000000*z - 4077522854361472019241382181267395823245094469733602966917)
    simp only [rightMark,fence,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
#print axioms lowerMarkHub
end
end LimitPath
