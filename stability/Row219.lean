import Grad19
import Rigid19
import Secant19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Row219
variable {i j k l r : ℝ}
def m0 (a b c d p : ℝ) := (20941*a*p^2 - 55228*a*p + 43422*a - 24839*b*p^2 + 21488*b*p + 18205*c*p^2 + 11735*c*p - 29940*c - 10439*d*p^2 + 12353*d*p - 1914*d + 3810*p^2 - 19920*p + 15452)/20000
theorem b0 (g : region19 a b c d) (hp : prob16 p) : |m0 a b c d p| ≤ 241/5000 := by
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
def m1 (a b c d p : ℝ) := (-24839*a*p^2 + 21488*a*p + 42020*b*p^2 - 25363*b*p + 13283*b - 17088*c*p^2 - 9501*c*p + 6291*d*p^2 - 7728*d*p + 1437*d - 7660*p^2 + 31470*p - 8318)/20000
theorem b1 (g : region19 a b c d) (hp : prob16 p) : |m1 a b c d p| ≤ 19/1000 := by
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
def m2 (a b c d p : ℝ) := (18205*a*p^2 + 11735*a*p - 29940*a - 17088*b*p^2 - 9501*b*p - 59832*c*p^2 + 114079*c*p - 55684*c - 26909*d*p^2 + 54935*d*p + 61496*p^2 - 120758*p + 42852)/20000
theorem b2 (g : region19 a b c d) (hp : prob16 p) : |m2 a b c d p| ≤ 279/5000 := by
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
def m3 (a b c d p : ℝ) := (-10439*a*p^2 + 12353*a*p - 1914*a + 6291*b*p^2 - 7728*b*p + 1437*b - 26909*c*p^2 + 54935*c*p + 26589*d*p^2 - 44204*d*p - 21299*d - 17726*p^2 + 31284*p + 10570)/20000
theorem b3 (g : region19 a b c d) (hp : prob16 p) : |m3 a b c d p| ≤ 229/5000 := by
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
def speed (a b c d p r : ℝ) := (20941*a^2*p + 20941*a^2*r - 55228*a^2 - 49678*a*b*p - 49678*a*b*r + 42976*a*b + 36410*a*c*p + 36410*a*c*r + 23470*a*c - 20878*a*d*p - 20878*a*d*r + 24706*a*d + 7620*a*p + 7620*a*r - 39840*a + 42020*b^2*p + 42020*b^2*r - 25363*b^2 - 34176*b*c*p - 34176*b*c*r - 19002*b*c + 12582*b*d*p + 12582*b*d*r - 15456*b*d - 15320*b*p - 15320*b*r + 62940*b - 59832*c^2*p - 59832*c^2*r + 114079*c^2 - 53818*c*d*p - 53818*c*d*r + 109870*c*d + 122992*c*p + 122992*c*r - 241516*c + 26589*d^2*p + 26589*d^2*r - 44204*d^2 - 35452*d*p - 35452*d*r + 62568*d)/40000
theorem speeds (g : region19 a b c d) (hp : prob16 p) (hr : prob16 r) :
 -400/1000 ≤ speed a b c d p r ∧ speed a b c d p r ≤ -310/1000 := by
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

def pre (a b c d p : ℝ) := (723/10000)*grad019 a b c d p+(23/125)*grad119 a b c d p+(10703/10000)*grad219 a b c d p+(1361/10000)*grad319 a b c d p
theorem stationary (g : region19 a b c d) (hp : prob16 p) (hw : Best (braid a b c d) p) :
 pre a b c d p=0 := by
 rw [pre,station019 hp g hw,station119 hp g hw,station219 hp g hw,station319 hp g hw]
 ring
theorem secant (a b c d i j k l p r : ℝ) :
 (k-c) = pre i j k l r - pre a b c d p + (r-p)*speed a b c d p r+
    (m0 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(i-a) +
     m1 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(j-b) +
     m2 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(k-c) +
     m3 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(l-d)) := by
 unfold pre grad019 grad119 grad219 grad319 speed m0 m1 m2 m3
 ring

theorem step (g : region19 a b c d) (z : region19 i j k l)
 (hp : prob16 p) (hr : prob16 r) (le : p≤r)
 (hw : Best (braid a b c d) p) (hv : Best (braid i j k l) r) :
   -400/1000*(r-p)-180/1000*size19 (i-a) (j-b) (k-c) (l-d)≤(k-c) ∧
   (k-c)≤-310/1000*(r-p)+180/1000*size19 (i-a) (j-b) (k-c) (l-d) := by
 have h:=mid19 g z
 have e:=secant a b c d i j k l p r
 rw [stationary z hr hv,stationary g hp hw] at e
 obtain ⟨z0,z1,z2,z3⟩:=sizes19 (i-a) (j-b) (k-c) (l-d)
 have pos:=(abs_nonneg _).trans z0
 obtain ⟨m,n⟩:=speeds g hp hr
 constructor <;> linarith only [pos,e,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr le),
   mul_le_mul_of_nonneg_left n (sub_nonneg.mpr le),abs_le.mp (absProd19 (b0 h hr) z0),abs_le.mp (absProd19 (b1 h hr) z1),abs_le.mp (absProd19 (b2 h hr) z2),abs_le.mp (absProd19 (b3 h hr) z3)]
end Row219

end
end LimitPath
