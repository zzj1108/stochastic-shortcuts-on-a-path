import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem lowerEndHub (o : Ordered4 a x y z) :
    bRef (27/100) (27/100) < starC false (27/100) (27/100) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 198333/1000000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (165423/250000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (782683/1000000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (541/625 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 463359/1000000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 11687/20000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 667267/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 120991/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 50977/250000))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 82917/1000000))
    have s10:=sq_nonneg (15650466084000000*a - 2293128000000000*x + 492604000000000*y + 713092674400000*z - 2589471264088653)
    have s11:=sq_nonneg (243314814854223504000000*x - 81130540102461340000000*y - 39386412657511021600000*z - 63406938624057280584147)
    have s12:=sq_nonneg (13426662606944208223952836000000*y - 9527421363273317077039498400000*z - 2261919609093877649818703730987)
    have s13:=sq_nonneg (45014551360507032099716516848875107500*z - 38964765950415020598812832460811057013)
    simp only [bRef,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 198333/1000000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (165423/250000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (782683/1000000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (541/625 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 463359/1000000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 11687/20000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 667267/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 120991/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 50977/250000))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 82917/1000000))
    have s10:=sq_nonneg (1581666084000000*a - 293128000000000*x + 492604000000000*y + 713092674400000*z - 1122547953688653)
    have s11:=sq_nonneg (424750613073561536000000*x - 125284345665152060000000*y - 72056889140069194400000*z - 120623594490841000657323)
    have s12:=sq_nonneg (98468283801704878328275524000000*y - 29912931630542467089735485600000*z - 51176854276175349864933510103883)
    have s13:=sq_nonneg (4830731948374462267128507589018753870000*z - 4181484004600915113386657335313682398093)
    simp only [bRef,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
#print axioms lowerEndHub
end
end LimitPath
