import Polynomial30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p q a x y z m s : ℝ}

def mass30 (v : ℝ) := 2*v*(1-v)

theorem mass_bound30 (s0 : 0≤s) (s1 : s≤1) : 0≤mass30 s ∧ mass30 s≤1/2 := by
  unfold mass30
  exact ⟨mul_nonneg (by linarith) (by linarith),by nlinarith [sq_nonneg (2*s-1)]⟩

theorem d_bound30 (s0 : 0≤s) (s1 : s≤1) : 0≤d30 s ∧ d30 s≤1/3 :=
  ⟨floor30 s0 s1 (by norm_num [d30]) (by norm_num [d30]),ceiling30 s⟩

def sx30 (m x y z : ℝ) := (1+m)*mass30 x-d30 (y-x)-m*d30 (z-x)

theorem sx_range30 (h : Cell30 a x y z) (o : Interior a x y z)
    (l : 1/2≤m) (u : m≤1) : 1/6≤sx30 m x y z ∧ sx30 m x y z≤1 := by
  obtain ⟨a0,a1,x0,x1,y0,y1,z0,z1⟩:=h
  obtain ⟨_,_,xy,yz,_⟩:=o
  have b:=mass_bound30 (s:=x) (by linarith) (by linarith)
  have c:=d_bound30 (s:=y-x) (by linarith) (by linarith)
  have d:=d_bound30 (s:=z-x) (by linarith) (by linarith)
  have w:=mul_le_mul_of_nonneg_right u d.1
  have k:=mul_le_mul_of_nonneg_right l b.1
  unfold sx30
  constructor
  · rcases le_total x (72/100) with i|i
    · have e : 40/100≤mass30 x := by unfold mass30;nlinarith
      have f : d30 (y-x)≤16/100 := roof30 (h:=18/100) (by linarith) (by norm_num) (by norm_num [d30])
      have g : d30 (z-x)≤23/100 := roof30 (h:=29/100) (by linarith) (by norm_num) (by norm_num [d30])
      linarith only [e,f,g,w,k]
    · have e : 295/1000≤mass30 x := by unfold mass30;nlinarith
      have f : d30 (y-x)≤93/1000 := roof30 (h:=10/100) (by linarith) (by norm_num) (by norm_num [d30])
      have g : d30 (z-x)≤177/1000 := roof30 (h:=21/100) (by linarith) (by norm_num) (by norm_num [d30])
      linarith only [e,f,g,w,k]
  · linarith only [b.2,mul_le_mul_of_nonneg_right u b.1,c.1,mul_nonneg (show 0≤m by linarith) d.1]

def sa30 (m a y z : ℝ) := -gl a y-(1+m)*gl a z
def sy30 (a x y z : ℝ) := -gr a y+d30 (y-x)-d30 (z-y)
def sz30 (m a x y z : ℝ) := -(1+m)*d30 (z-a)+m*d30 (z-x)+d30 (z-y)

theorem motion30 (o : Interior a x y z) (l : 1/2≤m) (u : m≤1) :
    |sa30 m a y z|≤3/2 ∧ |sy30 a x y z|≤3/2 ∧ |sz30 m a x y z|≤3/2 := by
  obtain ⟨h,i,j,k,r⟩:=o
  have d (s t : ℝ) (s0 : 0≤s) (st : s≤t) (t1 : t≤1) :=
    d_bound30 (s:=t-s) (by linarith) (by linarith)
  have ay:=d a y h.le (by linarith) (by linarith)
  have az:=d a z h.le (by linarith) r.le
  have xy:=d x y (by linarith) j.le (by linarith)
  have xz:=d x z (by linarith) (by linarith) r.le
  have yz:=d y z (by linarith) k.le r.le
  have A:=mass_bound30 h.le (by linarith)
  have Y:=mass_bound30 (s:=y) (by linarith) (by linarith)
  have g : -1/2≤gl a y ∧ gl a y≤1/2 ∧ -1/2≤gl a z ∧ gl a z≤1/2 ∧
      -1/2≤gr a y ∧ gr a y≤1/2 := by
    unfold mass30 at A Y
    unfold d30 at ay az
    unfold gl gr
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [A,Y,ay,az]
  have f : 0≤1+m:=by linarith
  have v : 0≤m:=by linarith
  simp only [sa30,sy30,sz30,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [u,l,g,xy,yz,az,xz,mul_le_mul_of_nonneg_left g.2.2.1 f,
      mul_le_mul_of_nonneg_left g.2.2.2.1 f,mul_nonneg v az.1,mul_nonneg v xz.1,
      mul_le_mul_of_nonneg_right u az.1,mul_le_mul_of_nonneg_right u xz.1]

#print axioms sx_range30
#print axioms motion30
end
end LimitPath
