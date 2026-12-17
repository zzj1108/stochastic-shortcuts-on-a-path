import Sector25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology


def R25 (p a x y : ℝ) :=
  (-3+p)*L25 a x+(-2+p)*L25 a y+(1-p)*(2-p)*D25 a x+(1-p)^2*D25 a y+
  K25*|x-y|+(2-p)*(P25 a (min x y) (max x y)+p*C25 a (min x y) (max x y))

theorem both25 (hp : 0≤p) (l : valid (edge25 p a x)) (m : valid (edge25 p a y)) :
    H23 (A+p*a) (B+p*x) (B+p*y)-single anchor=
    -p*K25*|x-y|+p^2*(P25 a (min x y) (max x y)+p*C25 a (min x y) (max x y)) := by
  rcases le_total x y with q|q
  · rw [min_eq_left q,max_eq_right q,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr q)]
    exact two25 hp q l
  · rw [min_eq_right q,max_eq_left q,abs_of_nonneg (sub_nonneg.mpr q)]
    rw [H23,min_comm,max_comm]
    exact two25 hp q m

theorem full25 (hp : 0≤p) (l : valid (edge25 p a x)) (m : valid (edge25 p a y)) :
    energy (layout25 p a x y) p-refCost p=p^3*(Q25 a x y+p*R25 p a x y) := by
  change valid (A+p*a,B+p*x) at l
  change valid (A+p*a,B+p*y) at m
  obtain ⟨s0,t0,u0⟩:=twin_states23 straight_area l.1 l.2.1 l.2.2 m.2.1 m.2.2
  rw [layout25,expansion,s0,t0,u0]
  rw [eq_add_of_sub_eq (one25 (a:=a) (x:=x) (p:=p) l),
    eq_add_of_sub_eq (one25 (a:=a) (x:=y) (p:=p) m),
    eq_add_of_sub_eq (both25 (a:=a) (x:=x) (y:=y) hp l m)]
  unfold Q25 R25
  ring

def E25 (a x y t : ℝ) := 2*L25 a (x+t*V/2)+L25 a (y-t*V)

theorem exact25 (q : t=1 ∨ t= -1) (h0 : |x-y|=t*(y-x)) (a : ℝ) :
    Q25 a x y= -3*W/4+E25 a x y t := by
  rw [Q25,h0,constant_W]
  unfold E25 L25 K25
  rcases q with rfl|rfl <;> ring

theorem lower25 (a x : ℝ) : (a^2+x^2)/2≤L25 a x := by
  unfold L25
  linarith only [mul_le_mul_of_nonneg_right param.1 (sq_nonneg (x-a)),
    mul_le_mul_of_nonneg_right param.2.2.1 (sq_nonneg (x+a))]

theorem dist25 (a x y t : ℝ) :
    a^2+(x+t*V/2)^2+(y-t*V)^2≤2*E25 a x y t := by
  unfold E25
  linarith only [lower25 a (x+t*V/2),lower25 a (y-t*V),sq_nonneg a,sq_nonneg (x+t*V/2)]

theorem cont25 : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => R25 z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold R25 P25 C25 L25 D25
  fun_prop

#print axioms full25
#print axioms exact25
#print axioms cont25
end
end LimitPath
