import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem lowerFarHub (o : Ordered4 a x y z) :
    bFar (27/100) (19/50) < starC false (27/100) (19/50) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 97307/500000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (634429/1000000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (97111/125000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (174429/200000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 87963/200000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 291137/500000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 677531/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 142459/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 59429/250000))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 95257/1000000))
    have s10:=sq_nonneg (7627750116000000*a - 1240740000000000*x + 222139800000000*y + 321402122400000*z - 1150195096549543)
    have s11:=sq_nonneg (2248479108497913476000000*x - 817446422510045700000000*y - 345247509524263545600000*z - 490328229988978148426573)
    have s12:=sq_nonneg (3598054815496645911598196000000*y - 2704232191949194238634119200000*z - 436793141723168588070872931091)
    have s13:=sq_nonneg (392960325066471862713014961847200000*z - 342718385138881969050231076092086561)
    simp only [bFar,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 97307/500000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (634429/1000000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (97111/125000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (174429/200000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 87963/200000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 291137/500000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 677531/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 142459/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 59429/250000))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 95257/1000000))
    have s10:=sq_nonneg (954150116000000*a - 240740000000000*x + 222139800000000*y + 321402122400000*z - 485848106149543)
    have s11:=sq_nonneg (1484551056031940428000000*x - 525084731145137100000000*y - 268093822920310636800000*z - 300092973919114709879719)
    have s12:=sq_nonneg (1315387230597290530742084000000*y - 448971170387893904756336800000*z - 630339477694813148620547989039)
    have s13:=sq_nonneg (3813571725628191956831973340143053600000*z - 3325987527785159258897831515605475850493)
    simp only [bFar,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
#print axioms lowerFarHub
end
end LimitPath
