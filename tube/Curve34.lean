import Track34
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33


variable {X Y : Site} {p q : Rate} {d s r : ℝ}
def Wide (X : Site) := Within X baseSite (101/10000)
theorem Inner.outer (a : Inner X) : Outer X := by
  have b:=a.core
  simp only [Core,region19,near19,abs_le] at b
  simp only [Outer,region34,near34,abs_le]
  repeat' first | constructor | linarith only [b]
theorem Inner.wide (a : Inner X) : Wide X := fun i=>(a i).trans (by norm_num)
theorem Wide.order (a : Wide X) : shortLeft (X 0) (X 1) (X 2) (X 3) := by
  have c:=a 0
  have d:=a 1
  have e:=a 2
  have f:=a 3
  norm_num [baseSite,site,abs_le,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide] at c d e f
  unfold shortLeft Ordered4
  repeat' first | constructor | linarith only [c,d,e,f]
theorem poly_eq (p : Rate) {X : Site} (h : Wide X) : Split33.poly p X = cost (wire X) p := by
  unfold cost expected wire
  rw [w_formula h.order]
  rfl

theorem amplify {X Y : Site} (p : Rate) (h : Inner X) (g : Inner Y) (s : ℝ)
    (e : Wide (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) s))
    (f : Wide (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) (-s))) :
    s^2*Split33.bend X Y p =
    cost (wire (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) s)) p+
    cost (wire (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) (-s))) p-
    2*cost (wire (Split33.midpoint X Y)) p := by
  have r:=Split33.polynomial p (Split33.midpoint X Y) (Split33.delta X Y) s
  have a : Split33.step (Split33.midpoint X Y) (Split33.delta X Y) 1=Y:=by funext i;simp only [Split33.step,Split33.midpoint,Split33.delta];ring
  have b : Split33.step (Split33.midpoint X Y) (Split33.delta X Y) (-1)=X:=by funext i;simp only [Split33.step,Split33.midpoint,Split33.delta];ring
  unfold sec at r
  rw [a,b,poly_eq p e,poly_eq p f,poly_eq p (h.mid g).wide,poly_eq p g.wide,
    poly_eq p h.wide,add_comm (cost (wire Y) p)] at r
  exact r.symm
theorem extend (a : Inner X) (b : Inner Y) (k : Within X Y d) (m : |s| * d=1/100) :
    Wide (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) s) := by
  intro i
  have z : |s * Split33.delta X Y i| ≤ 1/200 := by
    rw [abs_mul,Split33.delta,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_sub_comm]
    linarith only [mul_le_mul_of_nonneg_left (k i) (abs_nonneg s),m]
  have e:=(a.mid b) i
  simp only [Split33.step,abs_le] at z e ⊢
  constructor <;> linarith only [z,e]


theorem scaled (h : Around p r) (a : Inner X) (b : Inner Y) (k : Within X Y d)
    (m : |s| * d=1/100) :
    s^2*Split33.bend X Y (diag r) - s^2*Split33.bend X Y p ≤ 12*radius := by
  have v:=extend a b k m
  have w:=extend a b k (s:= -s) (by rw [abs_neg];exact m)
  have j:Tube p:=⟨r,h⟩
  have z (u : Trio):=(abs_le.mp (Tube34.compare j.prob (diag_prob h.1) h.2
     (unit_close u (wire (Split33.midpoint X Y))))).1
  rw [amplify (diag r) a b s v w,amplify p a b s v w]
  linarith only [z (wire (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) s)),
     z (wire (Split33.step (Split33.midpoint X Y) (Split33.delta X Y) (-s)))]
theorem growth (hp : Tube p) (a : Inner X) (b : Inner Y) (k : Within X Y d)
    (hd : 0<d) (n : d^2 ≤ Split33.sq X Y) : d^2/75 ≤ Split33.bend X Y p := by
  let t:=1/(100*d)
  have m : |t| * d=1/100 := by
    unfold t
    rw [abs_of_pos (by positivity : 0<1/(100*d))]
    field_simp
    ring
  obtain ⟨r,h⟩:=hp
  have g:=scaled h a b k m
  have e : (100*d)^2*t^2=1:=by unfold t;field_simp
  have f:=mul_le_mul_of_nonneg_left g (sq_nonneg (100*d))
  rw [mul_sub,←mul_assoc,←mul_assoc _ (t^2) (Split33.bend X Y p),e,one_mul,one_mul] at f
  unfold radius at f
  linarith only [n,f,curvature h.1 a.outer b,sq_nonneg d]

theorem lipschitz (hp : Tube p) (hq : Tube q) (a : Inner X) (b : Inner Y)
    (i : Win (wire X) p) (j : Win (wire Y) q) (l : Apart p q s) :
    Within X Y (2700*s) := by
  obtain ⟨d,h,k,n⟩:=Split33.largest X Y
  have f : 0≤s := (abs_nonneg _).trans (l 0)
  suffices e : d≤2700*s from fun t=>(k t).trans e
  by_contra! z
  have m : 0<d:=by linarith only [z,f]
  have r:=growth hp a b k m n
  unfold Split33.bend at r
  have u:=i.2 _ (a.mid b).core.mem
  have v:=j.2 _ a.core.mem
  have t:=(abs_le.mp (Tube34.compare hp.prob hq.prob l (data_close k.sym.wires))).2
  linarith only [t,u,v,r,mul_lt_mul_of_pos_right z m]

theorem unique (hp : Tube p) (a : Inner X) (b : Inner Y)
    (i : Win (wire X) p) (j : Win (wire Y) p) : X=Y := by
  have h:=lipschitz hp hp a b i j (s:=0) (by intro u;simp)
  funext n
  have f:=h n
  simpa [sub_eq_zero] using f

#print axioms growth
#print axioms lipschitz
#print axioms unique

end Tube34
end
end LimitPath
