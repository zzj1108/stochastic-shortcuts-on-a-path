import Project20
import StabilityMain
set_option autoImplicit false
set_option maxHeartbeats 24000000
namespace LimitPath
noncomputable section
variable {p r e t a b c d i j k l : ℝ} {w u : Trio}

theorem representative20 (hp : prob16 p) :
 ∃ a b c d, canonical19 p a b c d := by
 obtain ⟨a,b,c,d,h,_,o,_⟩:=interval19 hp
 exact ⟨a,b,c,d,h,o⟩

theorem anchor_motion20 (hp : prob16 p) (hr : prob16 r) (m : p≤r)
 (x : canonical19 p a b c d) (y : canonical19 r i j k l) :
 motion (braid a b c d) (braid i j k l) ≤ 7/4*(r-p) := by
 have g:=motion19 hp hr m x y
 unfold travel19 at g
 have A : a-i≥0 := by linarith
 have B : j-b≥0 := by linarith
 have C : c-k≥0 := by linarith
 have D : l-d≥0 := by linarith
 rw [motion,show List.finRange 3=[0,1,2] from rfl]
 simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,shift,
   braid0,braid1,braid2,abs_of_nonpos (show i-a≤0 by linarith),abs_of_nonneg B,abs_of_nonneg C,
   abs_of_nonpos (show d-l≤0 by linarith)]
 linarith only [m,g]

theorem upper20 (hp : prob16 p) (hr : prob16 r) (x : Best w p) (y : Best u r) :
 energy w r ≤ energy u r+r*(7*(r-p)^2) := by
 obtain ⟨a,b,c,d,f⟩:=representative20 hp
 obtain ⟨i,j,k,l,g⟩:=representative20 hr
 have h : energy (braid a b c d) r ≤ energy (braid i j k l) r+r*(7*(r-p)^2) := by
   rcases le_total p r with m|m
   · exact (quadratic20 (prob20 hp) (prob20 hr) (by linarith [hp.1]) m
       f.2 g.2 (anchor_motion20 hp hr m f g)).1
   · rw [show (r-p)^2=(p-r)^2 by ring]
     exact (quadratic20 (prob20 hr) (prob20 hp) (by linarith [hr.1]) m
       g.2 f.2 (anchor_motion20 hr hp m g f)).2
 have ew : energy w r=energy (braid a b c d) r := by
   obtain ⟨v,z,s,t,C,_,F,H,_⟩:=(stable_interval19 hp).2
   obtain ⟨rfl,rfl,rfl,rfl⟩:=H _ _ _ _ f
   rcases (F w).mp x with h|h
   · exact (cost18 h r).symm
   · rw [← flip_energy w r]; exact (cost18 h r).symm
 rw [ew]
 linarith only [h,g.2.2 u y.1]

theorem inner20 (hp : prob16 p) (x : canonical19 p a b c d) :
 |a-174771/1000000|≤6/1000 ∧ |b-281289/1000000|≤6/1000 ∧
 |c-681191/1000000|≤6/1000 ∧ |d-832689/1000000|≤6/1000 := by
 have h : prob16 (1/4) := by norm_num [prob16]
 obtain ⟨i,j,k,l,y⟩:=representative20 h
 have T:=table19.2.2.1
 rw [show (250/1000:ℝ)=1/4 by norm_num] at T
 have t:=T i j k l y
 simp only [size19,max_le_iff,abs_le] at t
 unfold prob16 at hp
 simp only [abs_le]
 rcases le_total p (1/4) with u|u
 · have v:=motion19 hp h u x y
   unfold travel19 at v
   repeat' first | constructor | linarith only [t,hp,u,v]
 · have v:=motion19 h hp u y x
   unfold travel19 at v
   repeat' first | constructor | linarith only [t,hp,u,v]

theorem radial20 (hp : prob16 p) (x : canonical19 p a b c d) (g : region20 i j k l)
 (h : Near20 (braid i j k l) p e) :
 norm16 (i-a) (j-b) (k-c) (l-d) ≤ 16*e := by
 have m : region19 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) := by
   have z:=inner20 hp x
   have f:=x.1
   simp only [region19,near19,region20,near20,abs_le] at z g f ⊢
   repeat' first | constructor | linarith only [z,g,f]
 have q:=x.2.2 _ (skew_bound (order19 m) (p:=0) le_rfl zero_le_one).1
 have t:=h.2 _ x.2.1
 rw [formula19 (order19 x.1),formula19 (order19 m)] at q
 rw [formula19 (order20 g),formula19 (order19 x.1)] at t
 have u:=block19 hp (Bend019.gap m) (Bend119.gap m) (Bend219.gap m)
 have v:=show 0<p by linarith [hp.1]
 apply le_of_mul_le_mul_left _ v
 unfold q19 mix19 at q t
 unfold mix19 at u
 linarith only [q,t,mul_le_mul_of_nonneg_left u v.le]

theorem distances20 (z : norm16 (i-a) (j-b) (k-c) (l-d) ≤ 16*(e+200*e))
 (g : e≤t^2) (h : 0≤t) : motion (braid i j k l) (braid a b c d)≤360*t := by
 unfold norm16 at z
 have aux (v : ℝ) (m : v^2≤3216*e) : |v|≤60*t := by
   apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤60*t)).mp
   rw [sq_abs]
   nlinarith only [m,g,sq_nonneg t]
 have f : |i-a|≤60*t ∧ |j-b|≤60*t ∧ |k-c|≤60*t ∧ |l-d|≤60*t := by
   refine ⟨aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_⟩
   all_goals linarith only [z,sq_nonneg (i-a),sq_nonneg (j-b),sq_nonneg (k-c),sq_nonneg (l-d)]
 rw [motion,show List.finRange 3=[0,1,2] from rfl]
 simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,shift,
   braid0,braid1,braid2,abs_sub_comm a i,abs_sub_comm b j]
 linarith only [f]

/-- Recover a curvature difference using three fixed nonzero probabilities. -/
theorem sample20 (t : ℝ)
 (f : ∀ q, Prob q → energy w q ≤ energy u q+q*t ∧ energy u q ≤ energy w q+q*t) :
 |bend w u|≤32*t := by
 have x:=f (1/4) (by norm_num [Prob])
 have y:=f (1/2) (by norm_num [Prob])
 have z:=f (3/4) (by norm_num [Prob])
 have g:=profile w u (1/4)
 have h:=profile w u (1/2)
 have k:=profile w u (3/4)
 unfold curve at g h k
 unfold bend
 rw [abs_le]
 constructor <;> linarith only [x,y,z,g,h,k]

theorem curvature20 (hp : prob16 p) (x : canonical19 p a b c d)
 (h : Near20 w p e) (g : e≤t^2) (k : 0≤t) :
 |bend w (braid a b c d)| ≤ 54000*t := by
 by_cases r : e≤1/5000000
 · obtain ⟨i,j,k',l,z⟩:=project20 hp h r
   have m:=radial20 hp x z.1 (shadow_near20 z h (prob20 hp))
   have n:=distances20 m g k
   have he : e≤t := by
     rcases le_total t 1 with j|j
     · nlinarith only [j,g,k]
     · linarith only [r,j]
   apply le_trans (b:=32*(560*t)) _ (by linarith only [k])
   apply sample20
   intro q hq
   have A:=continuum_motion (braid i j k' l) (braid a b c d) hq
   have B:=continuum_motion (braid a b c d) (braid i j k' l) hq
   rw [motion_rev20] at B
   constructor <;> linarith only [A,B,z.2 q hq,
     mul_le_mul_of_nonneg_left he hq.1,mul_le_mul_of_nonneg_left n hq.1]
 · have j : 24≤54000*t := by
     apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤24) (by positivity : 0≤54000*t)).mp
     linarith only [g,not_le.mp r]
   have A:=bend_bound w (braid a b c d)
   have B:=bend_bound (braid a b c d) w
   have C:=travel_cost20 h.1 x.2.1
   rw [motion_rev20] at B
   unfold bend at *
   rw [abs_le]
   constructor <;> linarith only [A,B,C,j]

#print axioms upper20
#print axioms inner20
#print axioms radial20
#print axioms curvature20
end
end LimitPath
