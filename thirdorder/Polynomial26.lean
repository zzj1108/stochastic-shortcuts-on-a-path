import Wings26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


theorem weak26 (h0 : 0≤a) (hl : a≤x) (m : x≤y) (r : y≤z) (t : z≤1) (p : ℝ) :
    energy (triple a x y z) p=area base+p*orderedCost p a x y z := by
  have h:=expansion (triple a x y z) p
  unfold S T at h
  rw [triple0,triple1,triple2,
    part_cost h0 hl (m.trans (r.trans t)),part_cost h0 (hl.trans m) (r.trans t),
    part_cost h0 ((hl.trans m).trans r) t,
    open_pair (triple0 ..) (triple1 ..) h0 hl m (r.trans t),
    open_pair (triple0 ..) (triple2 ..) h0 hl (m.trans r) t,
    open_pair (triple1 ..) (triple2 ..) h0 (hl.trans m) r t,
    open_triple h0 hl m r t] at h
  unfold refCost at h
  unfold orderedCost
  linarith only [h]


def I26 (x y : ℝ) := (y-x)^2/2+τ*(y^2-x^2)
def J26 (x y : ℝ) := -(y-x)^3/4+2*(y^3-x^3)/3

theorem increment26 (p x y : ℝ) : part (B+p*x) (B+p*y)=
    -p*K25*(y-x)+p^2*I26 x y+p^3*J26 x y := by
  rw [k25]
  unfold part gain A B I26 J26
  ring

theorem single26 (v0 : valid (A,B+p*x)) :
    part A (B+p*x)=single anchor-area base+p^2*L25 0 x+p^3*D25 0 x := by
  have f : valid (edge25 p 0 x):=by simpa only [edge25,mul_zero,add_zero] using v0
  have h0:=one25 f
  rw [mul_zero,add_zero,J23,←single17 straight_area v0,part_cost v0.1 v0.2.1 v0.2.2] at h0
  linarith only [h0]

def cubic26 (x y z : ℝ) := L25 0 x+L25 0 y+L25 0 z-2*K25*(z-x)
def quart26 (x y z : ℝ) := D25 0 x+D25 0 y+D25 0 z-L25 0 y-2*L25 0 z+
  K25*(z-x)+I26 x y+I26 x z+I26 y z
def rest26 (p x y z : ℝ) := -D25 0 y+(p-2)*D25 0 z+L25 0 z-I26 x z+
  J26 x y+(1-p)*J26 x z+J26 y z

theorem poly26 (hp : SmallP p) (z0 : 0≤r) (g : r≤V*p)
    (c0 : Center26 (V*p) r (p*x) (p*y) (p*z)) :
    energy (star26 (p*x) (p*y) (p*z)) p=refCost p+p^3*cubic26 x y z+
       p^4*quart26 x y z+p^5*rest26 p x y z := by
  have m:=(feasible26 hp z0 g c0).1
  have a0 : valid (A,B+p*x):=valid_of_mem m 0
  have b0 : valid (A,B+p*y):=valid_of_mem m 1
  have d0 : valid (A,B+p*z):=valid_of_mem m 2
  obtain ⟨_,l,k,_⟩:=coords26 z0 g c0
  rw [star26,weak26 a0.1 a0.2.1 (add_le_add_left l B) (add_le_add_left k B) d0.2.2,
    orderedCost,single26 a0,single26 b0,single26 d0,increment26,increment26,increment26]
  unfold refCost cubic26 quart26 rest26
  ring

#print axioms poly26
end
end LimitPath
