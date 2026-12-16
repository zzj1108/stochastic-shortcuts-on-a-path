import Grad19
import Rigid19
import Secant19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Row119
variable {i j k l r : ℝ}
def m0 (a b c d p : ℝ) := (124399*a*p^2 - 94032*a*p + 11326*a - 121879*b*p^2 + 82738*b*p - 10558*c*p^2 + 15121*c*p - 4563*c - 39386*d*p^2 + 41045*d*p - 1659*d + 77006*p^2 - 53784*p + 1596)/20000
theorem b0 (g : region19 a b c d) (hp : prob16 p) : |m0 a b c d p| ≤ 123/5000 := by
 obtain ⟨ha,hb,hc,hd,hp,_⟩:=widths19 g hp hp
 unfold m0
 rw [abs_le]
 constructor <;> linarith only [abs_le.mp (absProd19 (absProd19 ha hp) hp),
     abs_le.mp (absProd19 ha hp),
     abs_le.mp ha,
     abs_le.mp (absProd19 (absProd19 hb hp) hp),
     abs_le.mp (absProd19 hb hp),
     abs_le.mp hb,
     abs_le.mp (absProd19 (absProd19 hc hp) hp),
     abs_le.mp (absProd19 hc hp),
     abs_le.mp hc,
     abs_le.mp (absProd19 (absProd19 hd hp) hp),
     abs_le.mp (absProd19 hd hp),
     abs_le.mp hd,
     abs_le.mp (absProd19 hp hp),
     abs_le.mp hp]
def m1 (a b c d p : ℝ) := (-121879*a*p^2 + 82738*a*p + 188805*b*p^2 - 253688*b*p + 69446*b + 23605*c*p^2 + 10973*c*p + 11633*d*p^2 - 49115*d*p + 37482*d - 103270*p^2 + 132576*p - 58452)/20000
theorem b1 (g : region19 a b c d) (hp : prob16 p) : |m1 a b c d p| ≤ 577/10000 := by
 obtain ⟨ha,hb,hc,hd,hp,_⟩:=widths19 g hp hp
 unfold m1
 rw [abs_le]
 constructor <;> linarith only [abs_le.mp (absProd19 (absProd19 ha hp) hp),
     abs_le.mp (absProd19 ha hp),
     abs_le.mp ha,
     abs_le.mp (absProd19 (absProd19 hb hp) hp),
     abs_le.mp (absProd19 hb hp),
     abs_le.mp hb,
     abs_le.mp (absProd19 (absProd19 hc hp) hp),
     abs_le.mp (absProd19 hc hp),
     abs_le.mp hc,
     abs_le.mp (absProd19 (absProd19 hd hp) hp),
     abs_le.mp (absProd19 hd hp),
     abs_le.mp hd,
     abs_le.mp (absProd19 hp hp),
     abs_le.mp hp]
def m2 (a b c d p : ℝ) := (-10558*a*p^2 + 15121*a*p - 4563*a + 23605*b*p^2 + 10973*b*p - 37910*c*p^2 + 10585*c*p - 10157*c + 10143*d*p^2 - 7239*d*p + 9296*p^2 + 7502*p + 4318)/20000
theorem b2 (g : region19 a b c d) (hp : prob16 p) : |m2 a b c d p| ≤ 193/10000 := by
 obtain ⟨ha,hb,hc,hd,hp,_⟩:=widths19 g hp hp
 unfold m2
 rw [abs_le]
 constructor <;> linarith only [abs_le.mp (absProd19 (absProd19 ha hp) hp),
     abs_le.mp (absProd19 ha hp),
     abs_le.mp ha,
     abs_le.mp (absProd19 (absProd19 hb hp) hp),
     abs_le.mp (absProd19 hb hp),
     abs_le.mp hb,
     abs_le.mp (absProd19 (absProd19 hc hp) hp),
     abs_le.mp (absProd19 hc hp),
     abs_le.mp hc,
     abs_le.mp (absProd19 (absProd19 hd hp) hp),
     abs_le.mp (absProd19 hd hp),
     abs_le.mp hd,
     abs_le.mp (absProd19 hp hp),
     abs_le.mp hp]
def m3 (a b c d p : ℝ) := (-39386*a*p^2 + 41045*a*p - 1659*a + 11633*b*p^2 - 49115*b*p + 37482*b + 10143*c*p^2 - 7239*c*p - 34578*d*p^2 + 74473*d*p - 49775*d + 23052*p^2 - 48486*p + 30858)/20000
theorem b3 (g : region19 a b c d) (hp : prob16 p) : |m3 a b c d p| ≤ 513/10000 := by
 obtain ⟨ha,hb,hc,hd,hp,_⟩:=widths19 g hp hp
 unfold m3
 rw [abs_le]
 constructor <;> linarith only [abs_le.mp (absProd19 (absProd19 ha hp) hp),
     abs_le.mp (absProd19 ha hp),
     abs_le.mp ha,
     abs_le.mp (absProd19 (absProd19 hb hp) hp),
     abs_le.mp (absProd19 hb hp),
     abs_le.mp hb,
     abs_le.mp (absProd19 (absProd19 hc hp) hp),
     abs_le.mp (absProd19 hc hp),
     abs_le.mp hc,
     abs_le.mp (absProd19 (absProd19 hd hp) hp),
     abs_le.mp (absProd19 hd hp),
     abs_le.mp hd,
     abs_le.mp (absProd19 hp hp),
     abs_le.mp hp]
def speed (a b c d p r : ℝ) := (124399*a^2*p + 124399*a^2*r - 94032*a^2 - 243758*a*b*p - 243758*a*b*r + 165476*a*b - 21116*a*c*p - 21116*a*c*r + 30242*a*c - 78772*a*d*p - 78772*a*d*r + 82090*a*d + 154012*a*p + 154012*a*r - 107568*a + 188805*b^2*p + 188805*b^2*r - 253688*b^2 + 47210*b*c*p + 47210*b*c*r + 21946*b*c + 23266*b*d*p + 23266*b*d*r - 98230*b*d - 206540*b*p - 206540*b*r + 265152*b - 37910*c^2*p - 37910*c^2*r + 10585*c^2 + 20286*c*d*p + 20286*c*d*r - 14478*c*d + 18592*c*p + 18592*c*r + 15004*c - 34578*d^2*p - 34578*d^2*r + 74473*d^2 + 46104*d*p + 46104*d*r - 96972*d)/40000
theorem speeds (g : region19 a b c d) (hp : prob16 p) (hr : prob16 r) :
 310/1000 ≤ speed a b c d p r ∧ speed a b c d p r ≤ 390/1000 := by
 obtain ⟨ha,hb,hc,hd,hp,hr⟩:=widths19 g hp hr
 unfold speed
 constructor <;> linarith only [abs_le.mp (absProd19 (absProd19 ha ha) hp),
     abs_le.mp (absProd19 (absProd19 ha ha) hr),
     abs_le.mp (absProd19 ha ha),
     abs_le.mp (absProd19 (absProd19 ha hb) hp),
     abs_le.mp (absProd19 (absProd19 ha hb) hr),
     abs_le.mp (absProd19 ha hb),
     abs_le.mp (absProd19 (absProd19 ha hc) hp),
     abs_le.mp (absProd19 (absProd19 ha hc) hr),
     abs_le.mp (absProd19 ha hc),
     abs_le.mp (absProd19 (absProd19 ha hd) hp),
     abs_le.mp (absProd19 (absProd19 ha hd) hr),
     abs_le.mp (absProd19 ha hd),
     abs_le.mp (absProd19 ha hp),
     abs_le.mp (absProd19 ha hr),
     abs_le.mp ha,
     abs_le.mp (absProd19 (absProd19 hb hb) hp),
     abs_le.mp (absProd19 (absProd19 hb hb) hr),
     abs_le.mp (absProd19 hb hb),
     abs_le.mp (absProd19 (absProd19 hb hc) hp),
     abs_le.mp (absProd19 (absProd19 hb hc) hr),
     abs_le.mp (absProd19 hb hc),
     abs_le.mp (absProd19 (absProd19 hb hd) hp),
     abs_le.mp (absProd19 (absProd19 hb hd) hr),
     abs_le.mp (absProd19 hb hd),
     abs_le.mp (absProd19 hb hp),
     abs_le.mp (absProd19 hb hr),
     abs_le.mp hb,
     abs_le.mp (absProd19 (absProd19 hc hc) hp),
     abs_le.mp (absProd19 (absProd19 hc hc) hr),
     abs_le.mp (absProd19 hc hc),
     abs_le.mp (absProd19 (absProd19 hc hd) hp),
     abs_le.mp (absProd19 (absProd19 hc hd) hr),
     abs_le.mp (absProd19 hc hd),
     abs_le.mp (absProd19 hc hp),
     abs_le.mp (absProd19 hc hr),
     abs_le.mp hc,
     abs_le.mp (absProd19 (absProd19 hd hd) hp),
     abs_le.mp (absProd19 (absProd19 hd hd) hr),
     abs_le.mp (absProd19 hd hd),
     abs_le.mp (absProd19 hd hp),
     abs_le.mp (absProd19 hd hr),
     abs_le.mp hd,
     abs_le.mp hp,
     abs_le.mp hr]

def pre (a b c d p : ℝ) := (319/10000)*grad019 a b c d p+(6683/5000)*grad119 a b c d p+(23/125)*grad219 a b c d p+(109/1250)*grad319 a b c d p
theorem stationary (g : region19 a b c d) (hp : prob16 p) (hw : Best (braid a b c d) p) :
 pre a b c d p=0 := by
 rw [pre,station019 hp g hw,station119 hp g hw,station219 hp g hw,station319 hp g hw]
 ring
theorem secant (a b c d i j k l p r : ℝ) :
 (j-b) = pre i j k l r - pre a b c d p + (r-p)*speed a b c d p r+
    (m0 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(i-a) +
     m1 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(j-b) +
     m2 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(k-c) +
     m3 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(l-d)) := by
 unfold pre grad019 grad119 grad219 grad319 speed m0 m1 m2 m3
 ring

theorem step (g : region19 a b c d) (z : region19 i j k l)
 (hp : prob16 p) (hr : prob16 r) (le : p≤r)
 (hw : Best (braid a b c d) p) (hv : Best (braid i j k l) r) :
   310/1000*(r-p)-160/1000*size19 (i-a) (j-b) (k-c) (l-d)≤(j-b) ∧
   (j-b)≤390/1000*(r-p)+160/1000*size19 (i-a) (j-b) (k-c) (l-d) := by
 have h:=mid19 g z
 have e:=secant a b c d i j k l p r
 rw [stationary z hr hv,stationary g hp hw] at e
 obtain ⟨z0,z1,z2,z3⟩:=sizes19 (i-a) (j-b) (k-c) (l-d)
 have pos:=(abs_nonneg _).trans z0
 obtain ⟨m,n⟩:=speeds g hp hr
 constructor <;> linarith only [pos,e,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr le),
   mul_le_mul_of_nonneg_left n (sub_nonneg.mpr le),abs_le.mp (absProd19 (b0 h hr) z0),abs_le.mp (absProd19 (b1 h hr) z1),abs_le.mp (absProd19 (b2 h hr) z2),abs_le.mp (absProd19 (b3 h hr) z3)]
end Row119

end
end LimitPath
