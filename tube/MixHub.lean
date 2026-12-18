import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem lowerMixHub (o : Ordered4 a x y z) :
    bRef highCut (27/100) < starC false highCut (27/100) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 49923/250000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (673017/1000000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (196177/250000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (862313/1000000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 18933/40000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 73127/125000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 662621/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 111691/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 11831/62500))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 15521/200000))
    have s10:=sq_nonneg (395889092842980110924000000*a - 55335000000000000000000000*x + 12818064067065771200000000*y + 18465234773108145012000000*z - 67795948698769866645294441)
    have s11:=sq_nonneg (2720353356841895293655215565649221362228000000*x - 857292811366287726827743776034021716100000000*y - 444628294069909013561204491181020770336000000*z - 774713679508633171539466312164981694492113977)
    have s12:=sq_nonneg (1435170439944045913135525053514480385087929721864074239292000000*y - 988421682078550113883401107810816533568203144508507733420000000*z - 273863500747708564704518536137322477879886804190876238424936569)
    have s13:=sq_nonneg (294830495236765523823324669181533785078699521124168300033938839344326731628000000*z - 254235602303867017790346126172597673212741478242963581017305703935808496905153891)
    simp only [highCut,bRef,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 49923/250000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (673017/1000000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (196177/250000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (862313/1000000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 18933/40000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 73127/125000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 662621/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 111691/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 11831/62500))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 15521/200000))
    have s10:=sq_nonneg (36342401043932110924000000*a - 5335000000000000000000000*x + 12818064067065771200000000*y + 18465234773108145012000000*z - 29648200720034373429294441)
    have s11:=sq_nonneg (496231781076731115040094120711767862228000000*x - 134197805937339802989777085317546716100000000*y - 82503515759051678198033675360582270336000000*z - 157522752356275877029035126688161838995113977)
    have s12:=sq_nonneg (1143798869034524294405635137689123937780045169694374239292000000*y - 331417810398650735160019982882142581271741757216391733420000000*z - 611762200446429632591521890699338245942067509650537417446186569)
    have s13:=sq_nonneg (290865492639148188717228971582364963039030121221248381461626551667039523876000000*z - 250816741175255050359716804138074101962363318774933448536814022518139543430901297)
    simp only [highCut,bRef,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
#print axioms lowerMixHub
end
end LimitPath
