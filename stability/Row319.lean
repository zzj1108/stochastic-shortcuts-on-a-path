import Grad19
import Rigid19
import Secant19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Row319
variable {i j k l r : ℝ}
def m0 (a b c d p : ℝ) := (37123*a*p^2 - 50682*a*p + 16840*a - 19439*b*p^2 + 17222*b*p - 1959*c*p^2 + 5643*c*p - 3684*c - 2913*d*p^2 + 13941*d*p - 11028*d + 3902*p^2 - 11700*p + 8744)/20000
theorem b0 (g : region19 a b c d) (hp : prob16 p) : |m0 a b c d p| ≤ 31/2000 := by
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
def m1 (a b c d p : ℝ) := (-19439*a*p^2 + 17222*a*p + 17542*b*p^2 - 29645*b*p + 15787*b + 2698*c*p^2 - 4165*c*p - 9593*d*p^2 + 18404*d*p - 8811*d + 1440*p^2 - 4326*p + 2386)/20000
theorem b1 (g : region19 a b c d) (hp : prob16 p) : |m1 a b c d p| ≤ 147/10000 := by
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
def m2 (a b c d p : ℝ) := (-1959*a*p^2 + 5643*a*p - 3684*a + 2698*b*p^2 - 4165*b*p - 19710*c*p^2 + 35725*c*p - 7204*c + 8083*d*p^2 - 15427*d*p + 548*p^2 + 382*p + 2988)/20000
theorem b2 (g : region19 a b c d) (hp : prob16 p) : |m2 a b c d p| ≤ 51/5000 := by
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
def m3 (a b c d p : ℝ) := (-2913*a*p^2 + 13941*a*p - 11028*a - 9593*b*p^2 + 18404*b*p - 8811*b + 8083*c*p^2 - 15427*c*p + 1467*d*p^2 + 16510*d*p - 41105*d - 978*p^2 - 5928*p + 37246)/20000
theorem b3 (g : region19 a b c d) (hp : prob16 p) : |m3 a b c d p| ≤ 433/10000 := by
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
def speed (a b c d p r : ℝ) := (37123*a^2*p + 37123*a^2*r - 50682*a^2 - 38878*a*b*p - 38878*a*b*r + 34444*a*b - 3918*a*c*p - 3918*a*c*r + 11286*a*c - 5826*a*d*p - 5826*a*d*r + 27882*a*d + 7804*a*p + 7804*a*r - 23400*a + 17542*b^2*p + 17542*b^2*r - 29645*b^2 + 5396*b*c*p + 5396*b*c*r - 8330*b*c - 19186*b*d*p - 19186*b*d*r + 36808*b*d + 2880*b*p + 2880*b*r - 8652*b - 19710*c^2*p - 19710*c^2*r + 35725*c^2 + 16166*c*d*p + 16166*c*d*r - 30854*c*d + 1096*c*p + 1096*c*r + 764*c + 1467*d^2*p + 1467*d^2*r + 16510*d^2 - 1956*d*p - 1956*d*r - 11856*d)/40000
theorem speeds (g : region19 a b c d) (hp : prob16 p) (hr : prob16 r) :
 80/1000 ≤ speed a b c d p r ∧ speed a b c d p r ≤ 120/1000 := by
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

def pre (a b c d p : ℝ) := (133/10000)*grad019 a b c d p+(109/1250)*grad119 a b c d p+(1361/10000)*grad219 a b c d p+(3809/10000)*grad319 a b c d p
theorem stationary (g : region19 a b c d) (hp : prob16 p) (hw : Best (braid a b c d) p) :
 pre a b c d p=0 := by
 rw [pre,station019 hp g hw,station119 hp g hw,station219 hp g hw,station319 hp g hw]
 ring
theorem secant (a b c d i j k l p r : ℝ) :
 (l-d) = pre i j k l r - pre a b c d p + (r-p)*speed a b c d p r+
    (m0 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(i-a) +
     m1 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(j-b) +
     m2 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(k-c) +
     m3 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(l-d)) := by
 unfold pre grad019 grad119 grad219 grad319 speed m0 m1 m2 m3
 ring

theorem step (g : region19 a b c d) (z : region19 i j k l)
 (hp : prob16 p) (hr : prob16 r) (le : p≤r)
 (hw : Best (braid a b c d) p) (hv : Best (braid i j k l) r) :
   80/1000*(r-p)-90/1000*size19 (i-a) (j-b) (k-c) (l-d)≤(l-d) ∧
   (l-d)≤120/1000*(r-p)+90/1000*size19 (i-a) (j-b) (k-c) (l-d) := by
 have h:=mid19 g z
 have e:=secant a b c d i j k l p r
 rw [stationary z hr hv,stationary g hp hw] at e
 obtain ⟨z0,z1,z2,z3⟩:=sizes19 (i-a) (j-b) (k-c) (l-d)
 have pos:=(abs_nonneg _).trans z0
 obtain ⟨m,n⟩:=speeds g hp hr
 constructor <;> linarith only [pos,e,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr le),
   mul_le_mul_of_nonneg_left n (sub_nonneg.mpr le),abs_le.mp (absProd19 (b0 h hr) z0),abs_le.mp (absProd19 (b1 h hr) z1),abs_le.mp (absProd19 (b2 h hr) z2),abs_le.mp (absProd19 (b3 h hr) z3)]
end Row319

end
end LimitPath
