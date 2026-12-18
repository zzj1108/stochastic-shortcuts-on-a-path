import Threshold24
import Spokes23
import Tiling
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology

def L25 (a x : ℝ) := aa*(x-a)^2+bb*(x+a)^2
def D25 (a x : ℝ) := -(x-a)^3/12+(x-a)*(x+a)^2/2
def K25 := (aa+bb)*V
def P25 (a x y : ℝ) := L25 a x+(y-x)^2/2+τ*(y^2-x^2)
def C25 (a x y : ℝ) := D25 a x-(y-x)^3/4+2*(y^3-x^3)/3
def edge25 (p a x : ℝ) : Edge := (A+p*a,B+p*x)
def layout25 (p a x y : ℝ) := triple (A+p*a) (B+p*x) (B+p*x) (B+p*y)

theorem k25 : K25=2*A*(1-A) := by
  unfold K25
  rw [add_mul,weight.1]
  unfold m1 m2 A
  linarith only [tau_eq]

theorem one25 (v0 : valid (edge25 p a x)) :
    J23 (A+p*a) (B+p*x)-single anchor=p^2*(L25 a x+p*D25 a x) := by
  have j:=single_dev v0
  rw [edge25,single17 straight_area v0] at j
  rw [J23,j]
  simp only [L25,D25,quadCost,dt,dz,A,B]
  ring

theorem two25 (hp : 0≤p) (g : x≤y) (v0 : valid (edge25 p a x)) :
    H23 (A+p*a) (B+p*x) (B+p*y)-single anchor=
    -p*K25*(y-x)+p^2*(P25 a x y+p*C25 a x y) := by
  have h0:=add_le_add_left (mul_le_mul_of_nonneg_left g hp) B
  rw [H23,min_eq_left h0,max_eq_right h0]
  have f:=one25 v0
  rw [k25]
  unfold P25 C25 F23
  unfold J23 at f
  simp only [gap17,tails17,A,B] at f ⊢
  linarith only [f]

theorem pair25 (hp : 0≤p) (a x y : ℝ) :
    mainPair (edge25 p a x) (edge25 p a y)=p*K25*|x-y| := by
  rw [reduced,show dt (edge25 p a x)-dt (edge25 p a y)=p*(x-y) by
        simp only [dt,edge25];ring,
      show dz (edge25 p a x)-dz (edge25 p a y)=p*(x-y) by
        simp only [dz,edge25];ring,min_self,abs_mul,abs_of_nonneg hp]
  rw [K25,add_mul,weight.1];ring

theorem quadratic25 (p a x : ℝ) : quadCost (edge25 p a x)=p^2*L25 a x := by
  simp only [quadCost,edge25,L25,dt,dz,A,B]
  ring

def Q25 (a x y : ℝ) := 2*L25 a x+L25 a y-2*K25*|x-y|

theorem lead25 (hp : 0≤p) (a x y : ℝ) :
    approx (layout25 p a x y) p=p^3*Q25 a x y := by
  change p*(quadCost (edge25 p a x)+quadCost (edge25 p a x)+quadCost (edge25 p a y))-
    p^2*(mainPair (edge25 p a x) (edge25 p a x)+mainPair (edge25 p a x) (edge25 p a y)+
    mainPair (edge25 p a x) (edge25 p a y))=_
  simp only [quadratic25,pair25 hp,sub_self,abs_zero,Q25]
  ring

#print axioms lead25
#print axioms two25
end
end LimitPath
