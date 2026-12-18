import Grad19
import Rigid19
import Secant19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Row019
variable {i j k l r : ℝ}
def m0 (a b c d p : ℝ) := (-33217*a*p^2 + 10966*a*p + 43848*a + 33159*b*p^2 - 21732*b*p + 994*c*p^2 - 11209*c*p + 10215*c + 31344*d*p^2 - 43329*d*p + 11985*d - 39366*p^2 + 63060*p - 27824)/20000
theorem b0 (g : region19 a b c d) (hp : prob16 p) : |m0 a b c d p| ≤ 497/10000 := by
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
def m1 (a b c d p : ℝ) := (33159*a*p^2 - 21732*a*p - 31107*b*p^2 + 18898*b*p + 1994*b - 4803*c*p^2 + 3591*c*p - 11741*d*p^2 + 11183*d*p + 558*d + 22482*p^2 - 12408*p - 1648)/20000
theorem b1 (g : region19 a b c d) (hp : prob16 p) : |m1 a b c d p| ≤ 27/2500 := by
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
def m2 (a b c d p : ℝ) := (994*a*p^2 - 11209*a*p + 10215*a - 4803*b*p^2 + 3591*b*p + 3604*c*p^2 + 11837*c*p - 15999*c - 5579*d*p^2 + 7349*d*p + 4072*p^2 - 15762*p + 9702)/20000
theorem b2 (g : region19 a b c d) (hp : prob16 p) : |m2 a b c d p| ≤ 91/5000 := by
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
def m3 (a b c d p : ℝ) := (31344*a*p^2 - 43329*a*p + 11985*a - 11741*b*p^2 + 11183*b*p + 558*b - 5579*c*p^2 + 7349*c*p + 1212*d*p^2 + 10625*d*p - 14671*d - 808*p^2 - 6906*p + 9426)/20000
theorem b3 (g : region19 a b c d) (hp : prob16 p) : |m3 a b c d p| ≤ 79/5000 := by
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
def speed (a b c d p r : ℝ) := (-33217*a^2*p - 33217*a^2*r + 10966*a^2 + 66318*a*b*p + 66318*a*b*r - 43464*a*b + 1988*a*c*p + 1988*a*c*r - 22418*a*c + 62688*a*d*p + 62688*a*d*r - 86658*a*d - 78732*a*p - 78732*a*r + 126120*a - 31107*b^2*p - 31107*b^2*r + 18898*b^2 - 9606*b*c*p - 9606*b*c*r + 7182*b*c - 23482*b*d*p - 23482*b*d*r + 22366*b*d + 44964*b*p + 44964*b*r - 24816*b + 3604*c^2*p + 3604*c^2*r + 11837*c^2 - 11158*c*d*p - 11158*c*d*r + 14698*c*d + 8144*c*p + 8144*c*r - 31524*c + 1212*d^2*p + 1212*d^2*r + 10625*d^2 - 1616*d*p - 1616*d*r - 13812*d)/40000
theorem speeds (g : region19 a b c d) (hp : prob16 p) (hr : prob16 r) :
 -150/1000 ≤ speed a b c d p r ∧ speed a b c d p r ≤ -110/1000 := by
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

def pre (a b c d p : ℝ) := (258/625)*grad019 a b c d p+(319/10000)*grad119 a b c d p+(723/10000)*grad219 a b c d p+(133/10000)*grad319 a b c d p
theorem stationary (g : region19 a b c d) (hp : prob16 p) (hw : Best (braid a b c d) p) :
 pre a b c d p=0 := by
 rw [pre,station019 hp g hw,station119 hp g hw,station219 hp g hw,station319 hp g hw]
 ring
theorem secant (a b c d i j k l p r : ℝ) :
 (i-a) = pre i j k l r - pre a b c d p + (r-p)*speed a b c d p r+
    (m0 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(i-a) +
     m1 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(j-b) +
     m2 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(k-c) +
     m3 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) r*(l-d)) := by
 unfold pre grad019 grad119 grad219 grad319 speed m0 m1 m2 m3
 ring

theorem step (g : region19 a b c d) (z : region19 i j k l)
 (hp : prob16 p) (hr : prob16 r) (le : p≤r)
 (hw : Best (braid a b c d) p) (hv : Best (braid i j k l) r) :
   -150/1000*(r-p)-100/1000*size19 (i-a) (j-b) (k-c) (l-d)≤(i-a) ∧
   (i-a)≤-110/1000*(r-p)+100/1000*size19 (i-a) (j-b) (k-c) (l-d) := by
 have h:=mid19 g z
 have e:=secant a b c d i j k l p r
 rw [stationary z hr hv,stationary g hp hw] at e
 obtain ⟨z0,z1,z2,z3⟩:=sizes19 (i-a) (j-b) (k-c) (l-d)
 have pos:=(abs_nonneg _).trans z0
 obtain ⟨m,n⟩:=speeds g hp hr
 constructor <;> linarith only [pos,e,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr le),
   mul_le_mul_of_nonneg_left n (sub_nonneg.mpr le),abs_le.mp (absProd19 (b0 h hr) z0),abs_le.mp (absProd19 (b1 h hr) z1),abs_le.mp (absProd19 (b2 h hr) z2),abs_le.mp (absProd19 (b3 h hr) z3)]
end Row019

end
end LimitPath
