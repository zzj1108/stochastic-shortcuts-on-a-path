import Secant30
import CellFaces30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z b l m n : ℝ} {u : Output4}

theorem riseA30 (hp : Range30 p) (h : Cell30 a x y z) (g : Cell30 b x y z) (r : a≤b) :
    (free30 p (a,x,y,z)).1 ≤ (free30 p (b,x,y,z)).1 := by
  have k : 0≤1-((aa30 p ((a+b)/2) ((x+x)/2) ((y+y)/2) ((z+z)/2))+(ax30 p ((a+b)/2) ((x+x)/2) ((y+y)/2) ((z+z)/2))+(ay30 p ((a+b)/2) ((x+x)/2) ((y+y)/2) ((z+z)/2))+(az30 p ((a+b)/2) ((x+x)/2) ((y+y)/2) ((z+z)/2)))/5 := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=coef30 hp (middle30 h g)
    have hf:=abs_le.mp h13
    linarith [hp.2]
  have s:=mul_nonneg k (sub_nonneg.mpr r)
  simp only [free30,ga,gl,gr,aa30,ax30,ay30,az30] at s ⊢
  linarith only [s]

theorem riseX30 (hp : Range30 p) (h : Cell30 a x y z) (g : Cell30 a l y z) (r : x≤l) :
    (free30 p (a,x,y,z)).2.1 ≤ (free30 p (a,l,y,z)).2.1 := by
  have k : 0≤1-4*((xx30 p ((a+a)/2) ((x+l)/2) ((y+y)/2) ((z+z)/2))+(ax30 p ((a+a)/2) ((x+l)/2) ((y+y)/2) ((z+z)/2))+(xy30 p ((a+a)/2) ((x+l)/2) ((y+y)/2) ((z+z)/2))+(xz30 p ((a+a)/2) ((x+l)/2) ((y+y)/2) ((z+z)/2)))/7 := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=coef30 hp (middle30 h g)
    have hf:=abs_le.mp h13
    linarith [hp.2]
  have s:=mul_nonneg k (sub_nonneg.mpr r)
  simp only [free30,gx,gl,gr,xx30,ax30,xy30,xz30] at s ⊢
  linarith only [s]

theorem riseY30 (hp : Range30 p) (h : Cell30 a x y z) (g : Cell30 a x m z) (r : y≤m) :
    (free30 p (a,x,y,z)).2.2.1 ≤ (free30 p (a,x,m,z)).2.2.1 := by
  have k : 0≤1-2*((yy30 p ((a+a)/2) ((x+x)/2) ((y+m)/2) ((z+z)/2))+(ay30 p ((a+a)/2) ((x+x)/2) ((y+m)/2) ((z+z)/2))+(xy30 p ((a+a)/2) ((x+x)/2) ((y+m)/2) ((z+z)/2))+(yz30 p ((a+a)/2) ((x+x)/2) ((y+m)/2) ((z+z)/2)))/5 := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=coef30 hp (middle30 h g)
    have hf:=abs_le.mp h13
    linarith [hp.2]
  have s:=mul_nonneg k (sub_nonneg.mpr r)
  simp only [free30,gy,gl,gr,yy30,ay30,xy30,yz30] at s ⊢
  linarith only [s]

theorem riseZ30 (hp : Range30 p) (h : Cell30 a x y z) (g : Cell30 a x y n) (r : z≤n) :
    (free30 p (a,x,y,z)).2.2.2 ≤ (free30 p (a,x,y,n)).2.2.2 := by
  have k : 0≤1-2*((zz30 p ((a+a)/2) ((x+x)/2) ((y+y)/2) ((z+n)/2))+(az30 p ((a+a)/2) ((x+x)/2) ((y+y)/2) ((z+n)/2))+(xz30 p ((a+a)/2) ((x+x)/2) ((y+y)/2) ((z+n)/2))+(yz30 p ((a+a)/2) ((x+x)/2) ((y+y)/2) ((z+n)/2)))/5 := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=coef30 hp (middle30 h g)
    have hf:=abs_le.mp h13
    linarith [hp.2]
  have s:=mul_nonneg k (sub_nonneg.mpr r)
  simp only [free30,gz,gl,gr,zz30,az30,xz30,yz30] at s ⊢
  linarith only [s]

theorem free_maps30 (hp : Range30 p) (h : Block30 u) : Block30 (free30 p u) := by
  rcases u with ⟨a,x,y,z⟩
  change Cell30 a x y z at h
  obtain ⟨a0,a1,x0,x1,y0,y1,z0,z1⟩:=h
  have t : Cell30 a x y z := ⟨a0,a1,x0,x1,y0,y1,z0,z1⟩
  have fa:=cellA30 hp x0 x1 y0 y1 z0 z1
  have ra0 : Cell30 (18/100) x y z := ⟨by norm_num,by norm_num,x0,x1,y0,y1,z0,z1⟩
  have ra1 : Cell30 (9/40) x y z := ⟨by norm_num,by norm_num,x0,x1,y0,y1,z0,z1⟩
  have fx:=cellX30 hp a0 a1 y0 y1 z0 z1
  have rx0 : Cell30 a (64/100) y z := ⟨a0,a1,by norm_num,by norm_num,y0,y1,z0,z1⟩
  have rx1 : Cell30 a (82/100) y z := ⟨a0,a1,by norm_num,by norm_num,y0,y1,z0,z1⟩
  have fy:=cellY30 hp a0 a1 x0 x1 z0 z1
  have ry0 : Cell30 a x (76/100) z := ⟨a0,a1,x0,x1,by norm_num,by norm_num,z0,z1⟩
  have ry1 : Cell30 a x (82/100) z := ⟨a0,a1,x0,x1,by norm_num,by norm_num,z0,z1⟩
  have fz:=cellZ30 hp a0 a1 x0 x1 y0 y1
  have rz0 : Cell30 a x y (79/100) := ⟨a0,a1,x0,x1,y0,y1,by norm_num,by norm_num⟩
  have rz1 : Cell30 a x y (93/100) := ⟨a0,a1,x0,x1,y0,y1,by norm_num,by norm_num⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have w:=riseA30 hp ra0 t a0
    simp only [free30] at w ⊢
    linarith only [w,fa.1]
  · have w:=riseA30 hp t ra1 a1
    simp only [free30] at w ⊢
    linarith only [w,fa.2]
  · have w:=riseX30 hp rx0 t x0
    simp only [free30] at w ⊢
    linarith only [w,fx.1]
  · have w:=riseX30 hp t rx1 x1
    simp only [free30] at w ⊢
    linarith only [w,fx.2]
  · have w:=riseY30 hp ry0 t y0
    simp only [free30] at w ⊢
    linarith only [w,fy.1]
  · have w:=riseY30 hp t ry1 y1
    simp only [free30] at w ⊢
    linarith only [w,fy.2]
  · have w:=riseZ30 hp rz0 t z0
    simp only [free30] at w ⊢
    linarith only [w,fz.1]
  · have w:=riseZ30 hp t rz1 z1
    simp only [free30] at w ⊢
    linarith only [w,fz.2]

#print axioms free_maps30
end
end LimitPath
