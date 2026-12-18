import Margin34
import MotionMain
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33


variable {p q : Rate} {X Y : Site} {r : ℝ}
def Outer (X : Site) := region34 (X 0) (X 1) (X 2) (X 3)
def Core (X : Site) := region19 (X 0) (X 1) (X 2) (X 3)
def baseSite := site (174771/10^6) (281289/10^6) (681191/10^6) (832689/10^6)
def Inner (X : Site) := Within X baseSite (51/10000)
def Track (X : Site) (r : ℝ) (e : ℝ) :=
 |X 0-174771/10^6+13/100*(r-1/4)|≤7/10000+e ∧
 |X 1-281289/10^6-35/100*(r-1/4)|≤12/10000+e ∧
 |X 2-681191/10^6+355/1000*(r-1/4)|≤135/100000+e ∧
 |X 3-832689/10^6-1/10*(r-1/4)|≤65/100000+e

theorem Inner.core (a : Inner X) : Core X := by
  have f:=a 0
  have g:=a 1
  have h:=a 2
  have i:=a 3
  norm_num [baseSite,site,abs_le,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide] at f g h i
  unfold Core region19 near19
  simp only [abs_le]
  repeat' first | constructor | linarith only [f,g,h,i]

theorem Inner.mid (a : Inner X) (b : Inner Y) : Inner (Split33.midpoint X Y) := by
  intro i
  rw [Split33.midpoint,abs_le]
  constructor <;> linarith only [abs_le.mp (a i),abs_le.mp (b i)]

theorem Core.mem (a : Core X) : wire X ∈ box 3 :=
  (skew_bound (order19 a) (p:=0) le_rfl zero_le_one).1

theorem track_inner (g : prob16 r) (t : Track X r (25/10^6)) : Inner X := by
  simp only [Track,abs_le] at t
  apply within4 <;> norm_num [baseSite,site,abs_le,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide] <;>
    constructor <;> linarith only [t,g.1,g.2]

theorem diagonal (g : prob16 r) (y : canonical19 r (Y 0) (Y 1) (Y 2) (Y 3)) :
    Track Y r (1/10^6) := by
  obtain ⟨a,b,c,d,k⟩:=core_exists16
  have f:=pinpoint16 k
  simp only [Locate16,ax16,bx16,cx16,dx16,abs_lt] at f
  have v : canonical19 (1/4) a b c d := by
    refine ⟨?_,best18 k⟩
    simp only [region19,near19,abs_le]
    repeat' first | constructor | linarith only [f]
  have h : prob16 (1/4) := by norm_num [prob16]
  rcases le_total (1/4) r with e|e
  · have u:=motion19 h g e v y
    simp only [travel19] at u
    simp only [Track,abs_le]
    repeat' first | constructor | linarith only [f,u,g.1,g.2]
  · have u:=motion19 g h e y v
    simp only [travel19] at u
    simp only [Track,abs_le]
    repeat' first | constructor | linarith only [f,u,g.1,g.2]

theorem gentle (x : Outer X) (y : Inner Y) : Core (Split33.midpoint X Y) := by
  have c:=y 0
  have d:=y 1
  have e:=y 2
  have f:=y 3
  norm_num [baseSite,site,abs_le,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide] at c d e f
  simp only [Outer,region34,near34,abs_le] at x
  simp only [Core,region19,near19,Split33.midpoint,abs_le]
  repeat' first | constructor | linarith only [c,d,e,f,x]

theorem curvature (g : prob16 r) (x : Outer X) (y : Inner Y) :
    Split33.sq X Y * (3/200) ≤ Split33.bend X Y (diag r) := by
  have h:=gentle x y
  simp only [Core,Split33.midpoint] at h
  have j:=block19 g (Bend019.gap h) (Bend119.gap h) (Bend219.gap h)
  simp only [Split33.bend,eq_diag,wire,Split33.sq,Split33.midpoint]
  rw [formula19 (order34 x),formula19 (order19 y.core),formula19 (order19 h)]
  have n : 0≤Split33.sq X Y:=by unfold Split33.sq norm16;positivity
  have m:=mul_le_mul_of_nonneg_right g.1 n
  unfold Split33.sq at m
  unfold q19 mix19
  unfold mix19 at j
  linarith only [m,mul_le_mul_of_nonneg_left j (show 0≤r by linarith [g.1])]

theorem follow (h : Around p r) (x : Outer X) (w : Win (wire X) p)
    (y : canonical19 r (Y 0) (Y 1) (Y 2) (Y 3)) : Within X Y (24/10^6) := by
  have v:=diagonal h.1 y
  have j : Inner Y := by
    apply track_inner h.1
    unfold Track at v ⊢
    repeat' first | constructor | linarith only [v]
  obtain ⟨d,n,k,m⟩:=Split33.largest X Y
  have a:=curvature h.1 x j
  have s:=gentle x j
  have c:=y.2.2 _ s.mem
  change energy (wire Y) r ≤ energy (wire (Split33.midpoint X Y)) r at c
  have t:Tube p:=⟨r,h⟩
  have z:=(abs_le.mp (Tube34.compare t.prob (diag_prob h.1) h.2 (data_close k.wires))).1
  simp only [Split33.bend,eq_diag] at a
  rw [eq_diag,eq_diag] at z
  have f : d≤24/10^6 := by
    by_contra! u
    unfold radius at z
    linarith only [a,c,w.2 _ j.core.mem,z,m,mul_pos (sub_pos.mpr u) (show 0<d by linarith only [u])]
  exact fun i=>(k i).trans f

theorem track (h : Around p r) (x : Outer X) (w : Win (wire X) p) : Track X r (25/10^6) := by
  obtain ⟨a,b,c,d,f,_,g,_⟩:=interval19 h.1
  have y : canonical19 r ((site a b c d) 0) ((site a b c d) 1)
    ((site a b c d) 2) ((site a b c d) 3) := ⟨f,g⟩
  have e:=follow (Y:=site a b c d) h x w y
  have m:=diagonal (Y:=site a b c d) h.1 y
  simp only [Track,abs_le] at m ⊢
  repeat' first | constructor | linarith only [m,abs_le.mp (e 0),abs_le.mp (e 1),abs_le.mp (e 2),abs_le.mp (e 3)]

#print axioms curvature
#print axioms follow
#print axioms track

end Tube34
end
end LimitPath
