import Expansions28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}

def shiftA28 (p a x y z : ℝ) := sysA (rA28 p a x y z) (rX28 p a x y z) (rY28 p a x y z) (rZ28 p a x y z)

def shift28 (p : ℝ) (v : Output4) : Output4 :=
  let a:=v.1
  let x:=v.2.1
  let y:=v.2.2.1
  let z:=v.2.2.2
  let s:=shiftA28 p a x y z
  (s,sysB s (rX28 p a x y z),sysB s (rY28 p a x y z),sysB s (rZ28 p a x y z))

def first28 : Output4 := (ca,cx,cy,cz)
def next28 : Output4 := (dA28,dX28,dY28,dZ28)

theorem shift_zero28 : shift28 0 first28=next28 := by
  obtain ⟨e,f,g,h⟩:=third_coords28
  change dA28=shiftA28 0 ca cx cy cz at e
  simp only [first28,next28,shift28,←e,←f,←g,←h]

theorem shift_cont28 : Continuous (fun u : ℝ × Output4=>shift28 u.1 u.2) := by
  have w (h : ℝ→ℝ→ℝ→ℝ→ℝ→ℝ) (q : Continuous (apply5 h)) :
      Continuous (fun u : ℝ × Output4=>h u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := q
  have f:=w rA28 (by unfold apply5 rA28;fun_prop)
  have g:=w rX28 (by unfold apply5 rX28;fun_prop)
  have h:=w rY28 (by unfold apply5 rY28;fun_prop)
  have k:=w rZ28 (by unfold apply5 rZ28;fun_prop)
  simp only [shift28,shiftA28,sysA,sysB]
  fun_prop

theorem sysadd28 (a b c d e f g h p : ℝ) :
    sysA (a+p*e) (b+p*f) (c+p*g) (d+p*h)=sysA a b c d+p*sysA e f g h := by
  unfold sysA;ring

theorem correction_step28 (p a x y z : ℝ) :
    correction p (p*a) (-V+p*x) (p*y) (V+p*z)=ca+p*shiftA28 p a x y z := by
  unfold correction shiftA28
  rw [expandA28,expandX28,expandY28,expandZ28,sysadd28,coeff_exact.1]
  rfl

theorem map_step28 (p : ℝ) (v : Output4) :
    map28 p v=first28+p • shift28 p v := by
  rcases v with ⟨a,x,y,z⟩
  simp only [map28,predicted,apply5,lift28,correction_step28,expandX28,expandY28,expandZ28,
    first28,shift28,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,Prod.mk.injEq]
  rw [coeff_exact.2.1,coeff_exact.2.2.1,coeff_exact.2.2.2]
  simp only [sysB]
  repeat' first | constructor | ring

theorem exact_shift28 (hp : Tiny p) (o : Canonical p a x y z) :
    output4 p a x y z=first28+p • shift28 p (output4 p a x y z) :=
  (fixed28 hp o).symm.trans (map_step28 p _)

#print axioms exact_shift28
#print axioms shift_cont28
end
end LimitPath
