import Triangle29
import Order29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {a x y z b l m n p : ℝ}

def arc29 (x y l m : ℝ) := (2-2*(y-x)-(m-l))/4*((m-y)-(l-x))^2

/-- The whole cubic remainder, with the weights of the open leaves
collected according to the leftmost and rightmost open locations. -/
theorem cost_id29 (p a x y z b l m n : ℝ) :
    let q:=1-p
    orderedCost p b l m n - orderedCost p a x y z -
      (ga p a x y z*(b-a) + gx p a x y z*(l-x) + gy p a x y z*(m-y) + gz p a x y z*(n-z)) =
    block29 1 (q^2) a x b l (b-a) (l-x) +
    block29 q q a y b m (b-a) (m-y) +
    block29 (q^2) 1 a z b n (b-a) (n-z) +
    p*arc29 x y l m + p*q*arc29 x z l n + p*arc29 y z m n := by
  simp only [orderedCost,ga,gx,gy,gz,gl,gr,part,gain,block29,form29,arc29]
  ring

theorem arc_pos29 (k : y-x≤1/2) (j : m-l≤1) : 0≤arc29 x y l m := by
  unfold arc29
  exact mul_nonneg (by linarith) (sq_nonneg _)

def penalty29 (a x y z b l m n : ℝ) :=
  (3*(b-a)^2+(l-x)^2+(m-y)^2+(n-z)^2)/40

theorem growth29 (hp : Range29 p) (r : Region29 a x y z) (i : Interior a x y z)
    (c : Critical p a x y z) (o : Ordered4 b l m n) :
    penalty29 a x y z b l m n ≤ orderedCost p b l m n - orderedCost p a x y z := by
  have u:=hp.1
  have v:=hp.2
  have q : 3/4 ≤ 1-p := by linarith
  have w : 1-p≤1 := by linarith
  have j : 3/4 ≤ (1-p)^2 := by nlinarith [sq_nonneg p]
  have k : (1-p)^2 ≤ 1 := by nlinarith
  obtain ⟨a0,a1,x0,xy,y0,y1,z0,z1⟩:=r
  have yz:=i.2.2.2.1
  obtain ⟨b0,bl,lm,mn,n1⟩:=o
  have f : Local29 1 ((1-p)^2) a x := ⟨by norm_num,le_rfl,j,k,a0,a1,x0,by linarith⟩
  have g : Local29 (1-p) (1-p) a y := ⟨q,w,q,w,a0,a1,by linarith,by linarith⟩
  have h : Local29 ((1-p)^2) 1 a z := ⟨j,k,by norm_num,le_rfl,a0,a1,by linarith,z1⟩
  have tl:=triangle29 f b0 bl (lm.trans (mn.trans n1)) (b-a) (l-x)
  have tm:=triangle29 g b0 (bl.trans lm) (mn.trans n1) (b-a) (m-y)
  have tn:=triangle29 h b0 (bl.trans (lm.trans mn)) n1 (b-a) (n-z)
  have d : 0≤p*(1-p) := mul_nonneg u.le (by linarith)
  have s : 0≤arc29 x y l m := arc_pos29 (by linarith) (by linarith)
  have t : 0≤arc29 x z l n := arc_pos29 (by linarith) (by linarith)
  have e : 0≤arc29 y z m n := arc_pos29 (by linarith) (by linarith)
  have id:=cost_id29 p a x y z b l m n
  obtain ⟨ga0,gx0,gy0,gz0⟩:=c
  simp only [ga0,gx0,gy0,gz0,zero_mul,add_zero,sub_zero] at id
  unfold penalty29
  linarith only [id,tl,tm,tn,mul_nonneg u.le s,mul_nonneg d t,mul_nonneg u.le e]

#print axioms cost_id29
#print axioms growth29
end
end LimitPath
