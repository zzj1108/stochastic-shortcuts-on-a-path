import Triangle30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {a x y z b l m n p : ℝ}

def penalty30 (a x y z b l m n : ℝ) :=
  (3*(b-a)^2+(l-x)^2+(m-y)^2+(n-z)^2)/100

theorem growth30 (hp : Range30 p) (r : Region30 a x y z) (i : Interior a x y z)
    (c : Critical p a x y z) (o : Ordered4 b l m n) :
    penalty30 a x y z b l m n ≤ orderedCost p b l m n - orderedCost p a x y z := by
  have u:=hp.1
  have v:=hp.2
  have q : 3/4 ≤ 1-p := by linarith
  have w : 1-p≤1 := by linarith
  have j : 9/16 ≤ (1-p)^2 := by nlinarith [sq_nonneg (p-1/4)]
  have k : (1-p)^2 ≤ 1 := by nlinarith
  obtain ⟨a0,a1,x0,xy,y0,y1,z0,z1⟩:=r
  have yz:=i.2.2.2.1
  obtain ⟨b0,bl,lm,mn,n1⟩:=o
  have f : Local30 1 ((1-p)^2) a x := ⟨by norm_num,le_rfl,j,k,a0,a1,x0,by linarith,Or.inl rfl⟩
  have g : Local30 (1-p) (1-p) a y := ⟨by linarith,w,by linarith,w,a0,a1,by linarith,by linarith,Or.inr (by linarith)⟩
  have h : Local30 ((1-p)^2) 1 a z := ⟨j,k,by norm_num,le_rfl,a0,a1,by linarith,z1,Or.inr (by linarith)⟩
  have tl:=triangle30 f b0 bl (lm.trans (mn.trans n1)) (b-a) (l-x)
  have tm:=triangle30 g b0 (bl.trans lm) (mn.trans n1) (b-a) (m-y)
  have tn:=triangle30 h b0 (bl.trans (lm.trans mn)) n1 (b-a) (n-z)
  have d : 0≤p*(1-p) := mul_nonneg u.le (by linarith)
  have s : 0≤arc29 x y l m := arc_pos29 (by linarith) (by linarith)
  have t : 0≤arc29 x z l n := arc_pos29 (by linarith) (by linarith)
  have e : 0≤arc29 y z m n := arc_pos29 (by linarith) (by linarith)
  have id:=cost_id29 p a x y z b l m n
  obtain ⟨ga0,gx0,gy0,gz0⟩:=c
  simp only [ga0,gx0,gy0,gz0,zero_mul,add_zero,sub_zero] at id
  unfold penalty30
  linarith only [id,tl,tm,tn,mul_nonneg u.le s,mul_nonneg d t,mul_nonneg u.le e]

#print axioms growth30
end
end LimitPath
