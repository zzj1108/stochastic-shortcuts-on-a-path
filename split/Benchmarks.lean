import WideFormula
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
def lowCut : ℝ:=222276269517/1000000000000
def highCut : ℝ:=222276269518/1000000000000
def leftMark : ℝ:=22218/100000
def rightMark : ℝ:=22238/100000
def fence (p : ℝ) := -34003956/100000000+265/1000*(p-22227627/100000000)
def hRef (u v : ℝ) := starC false u v (20097487143/100000000000) (68466824089/100000000000)
    (78652335620/100000000000) (85856097976/100000000000)
def bRef (u v : ℝ) := braidC u v (17307301117/100000000000) (29280389301/100000000000)
def bFar (u v : ℝ) := braidC u v (1645/10000) (3197/10000)
theorem cut_order : 1/5<leftMark ∧ leftMark<lowCut ∧ lowCut<highCut ∧
    highCut<rightMark ∧ rightMark<27/100 ∧ (27:ℝ)/100<19/50 := by
  norm_num [leftMark,lowCut,highCut,rightMark]

theorem far_end : bFar (19/50) (19/50)≤ -30295/100000 := by
  norm_num [bFar,braidC,symS,symT,symU,lineS,pairSum,lineU,charge,part,gain]
theorem middle_end : bFar (27/100) (27/100)≤bRef (27/100) (27/100) := by
  norm_num [bFar,bRef,braidC,symS,symT,symU,lineS,pairSum,lineU,charge,part,gain]
#print axioms cut_order
end
end LimitPath
