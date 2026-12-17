import QuarterMain
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {p a b c d : ℝ} {w : Trio}
def mix19 (x y s t u : ℝ) := (1-x)*(1-y)*s+((x+y)/2-x*y)*t+x*y*u
theorem controls19 {x y s t u k : ℝ} (l : x≤p) (r : p≤y) (o : x<y)
 (a : k≤mix19 x x s t u) (b : k≤mix19 x y s t u) (c : k≤mix19 y y s t u) :
 k≤mix19 p p s t u := by
 have e : 0 < (y-x)^2 := by have := sub_pos.mpr o; positivity
 apply le_of_mul_le_mul_left _ e
 have g := mul_le_mul_of_nonneg_left a (sq_nonneg (y-p))
 have h := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l))
 have j := mul_le_mul_of_nonneg_left c (sq_nonneg (p-x))
 unfold mix19 at *
 linarith only [g,h,j]
theorem block19 {s t u k : ℝ} (hp : prob16 p)
 (a : k≤mix19 (24/100) (24/100) s t u) (b : k≤mix19 (24/100) (26/100) s t u)
 (c : k≤mix19 (26/100) (26/100) s t u) : k≤mix19 p p s t u :=
 controls19 (by linarith [hp.1]) (by linarith [hp.2]) (by norm_num) a b c

def q19 (p a b c d : ℝ) := mix19 p p (lineS a b c d) (twoPart16 a b c d) (lineU a b c d)
theorem triple19 (o : shortLeft a b c d) :
    S (braid a b c d)=3*area base+lineS a b c d ∧
    T (braid a b c d)=3*area base+twoPart16 a b c d ∧
    U (braid a b c d)=area base+lineU a b c d := by
  obtain ⟨⟨ha,ab,bc,cd,hd⟩,l,r⟩:=o
  let w:=braid a b c d
  have s : S w=3*area base+lineS a b c d := by
    unfold S w lineS
    rw [braid0,braid1,braid2,part_cost ha (ab.trans bc) (cd.trans hd),
      part_cost ha ((ab.trans bc).trans cd) hd,part_cost (ha.trans ab) (bc.trans cd) hd]
    ring
  have L:=open_pair (show w 0=(a,c) from rfl) (show w 1=(a,d) from rfl)
    ha (ab.trans bc) cd hd
  have R:=open_pair (show flipped w 2=(1-d,1-b) from rfl)
    (show flipped w 1=(1-d,1-a) from rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [flip_score,score_swap,refl16,refl16] at R
  have M:=pair16 (show w 0=(a,c) from rfl) (show w 2=(b,d) from rfl)
    (by unfold safe16;repeat' first | constructor | linarith)
  rw [drift16,if_pos ab] at M
  have t : T w=3*area base+twoPart16 a b c d:=by
    unfold T twoPart16;rw [L,R,M];ring
  have h : ∀ u v : ℝ, fold16 u v u=0:=by
    intro u v;unfold fold16 part gain;rw [min_self,max_self];ring
  have g:=full16 ha ab bc cd hd ha ab cd hd
  rw [h,h,add_zero,add_zero] at g
  have z : U w=area base+lineU a b c d:=le_antisymm (braid_all ha ab bc cd hd) g
  exact ⟨s,t,z⟩
theorem formula19 (o : shortLeft a b c d) (p : ℝ) :
 energy (braid a b c d) p = area base + p*q19 p a b c d := by
 have f := expansion (braid a b c d) p
 obtain ⟨s,t,z⟩ := triple19 o
 rw [s,t,z] at f
 unfold refCost at f
 unfold q19 mix19
 linarith only [f]
def price19 (x y : ℝ) (w : Trio) := (192*10^12:ℝ)*mix19 (x/100) (y/100) (S w) (T w) (U w)
def limit19 (w : Trio) (m : ℝ) :=
 85121471687411+m ≤ price19 24 24 w ∧ 84555025081962+m ≤ price19 24 25 w ∧
 83993155042218+m ≤ price19 25 25 w ∧ 83428182205721+m ≤ price19 25 26 w ∧
 82867829245852+m ≤ price19 26 26 w

def lo19 : Trial15 :=
 ⟨175417/1000000,279529/1000000,682978/1000000,832191/1000000,by norm_num [shortLeft,Ordered4]⟩
def hi19 : Trial15 :=
 ⟨174129/1000000,283047/1000000,679428/1000000,833181/1000000,by norm_num [shortLeft,Ordered4]⟩
theorem trials19 :
 price19 24 24 lo19.plan ≤ 85121471687411+1350000000 ∧
 price19 24 25 lo19.plan ≤ 84555025081962+1350000000 ∧
 price19 25 25 lo19.plan ≤ 83993155042218+1350000000 ∧
 price19 25 25 hi19.plan ≤ 83993155042218+1350000000 ∧
 price19 25 26 hi19.plan ≤ 83428182205721+1350000000 ∧
 price19 26 26 hi19.plan ≤ 82867829245852+1350000000 := by
 obtain ⟨i,j,k⟩:=triple19 lo19.h
 obtain ⟨r,s,t⟩:=triple19 hi19.h
 simp only [price19,Trial15.plan,i,j,k,r,s,t,straight_area]
 norm_num [mix19,lo19,hi19,lineS,twoPart16,lineU,part,gain,tollIn]

theorem cap19 {m : ℝ} (hp : prob16 p) (hw : Best w p) (h : limit19 w m) : m≤1350000000 := by
 obtain ⟨g0,g1,g2,h2,h3,h4⟩:=trials19
 obtain ⟨i,j,k,r,s⟩:=h
 have cmp (v : Trial15) (a b : ℝ) (l : a/100≤p) (u : p≤b/100) (o : a<b)
    (x : m-1350000000≤price19 a a w-price19 a a v.plan)
    (y : m-1350000000≤price19 a b w-price19 a b v.plan)
    (z : m-1350000000≤price19 b b w-price19 b b v.plan) : m≤1350000000 := by
   let f := (192*10^12:ℝ)
   have t : m-1350000000 ≤ mix19 p p (f*(S w-S v.plan)) (f*(T w-T v.plan)) (f*(U w-U v.plan)) := by
     apply controls19 l u (by linarith)
     all_goals unfold price19 at x y z; unfold mix19 at x y z ⊢; dsimp only [f]; linarith only [x,y,z]
   have zero : curve (S w-S v.plan) (T w-T v.plan) (U w-U v.plan) p ≤ 0 := by
     apply le_of_mul_le_mul_left _ (show 0<p by linarith [hp.1])
     rw [← profile,mul_zero]
     exact sub_nonpos.mpr (hw.2 _ v.valid)
   unfold curve at zero
   unfold mix19 at t
   dsimp only [f] at t
   linarith only [zero,t]
 rcases le_total p (25/100) with a|a
 · apply cmp lo19 24 25 (by linarith [hp.1]) a (by norm_num) <;> linarith only [i,j,k,g0,g1,g2]
 · apply cmp hi19 25 26 a (by linarith [hp.2]) (by norm_num) <;> linarith only [k,r,s,h2,h3,h4]

#print axioms cap19
end
end LimitPath
