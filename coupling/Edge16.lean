import PolyIn
import PolyOut
import Chain16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def drift16 (a c d x : ℝ) :=
  if a≤x then (x-a)*tollIn a c d (x-a) else (a-x)*tollOut a c d (a-x)
def safe16 (a c d x : ℝ) :=
  0≤a ∧ 0≤x ∧ a≤c ∧ x≤c ∧ c≤d ∧ d≤1 ∧ x-a≤c-x ∧ x-a≤d-c ∧ a-x≤d-c

theorem cost16 (g : safe16 a c d x) :
    area (two (a,c) (x,d))=area base+part a c+part c d+drift16 a c d x := by
  obtain ⟨l,h,i,j,k,t,u,w,v⟩:=g
  unfold drift16
  split
  next z =>
    have q:=cross_matrix ⟨l,z,j,k,t⟩ u w
    have e:=cellsIn a c d (x-a) (sub_nonneg.mpr z)
    rw [show a+(x-a)=x by ring] at e
    exact q.trans e
  next z =>
    have q:=nest_matrix ⟨h,(lt_of_not_ge z).le,i,k,t⟩ v
    have e:=cellsOut a c d (a-x) (by linarith)
    rw [show a-(a-x)=x by ring] at e
    rw [show two (a,c) (x,d)=two (x,d) (a,c) from funext fun s=>funext (two_symm _ _ s)]
    exact q.trans e

theorem pair16 {w : Trio} {i j : Fin 3} (e : w i=(a,c)) (f : w j=(x,d))
    (g : safe16 a c d x) :
    score w [i,j]=area base+part a c+part c d+drift16 a c d x := by
  rw [score_swap]
  change area (two (w i) (w j))=_
  rw [e,f,cost16 g]

def panelGain16 (p a b c d e x : ℝ) :=
  (1-p)^2*(part x e-part a e)+
    p*(1-p)*(drift16 a c d x+part x b-part a b)+p^2*fold16 a b x

theorem collapse16 (p : ℝ) (hp : 0≤p) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (xb : x≤b) (cy : c≤y)
    (l : safe16 a c y x) (r : safe16 (1-d) (1-b) (1-x) (1-y)) :
    energy (layout16 a b c d a d) p+
      p*(panelGain16 p a b c y y x+panelGain16 p (1-d) (1-c) (1-b) (1-x) (1-a) (1-y))
      ≤energy (layout16 a b c d x y) p := by
  let v:=layout16 a b c d x y
  let w:=layout16 a b c d a d
  have L:=pair16 (show v 0=(a,c) from rfl) (show v 1=(x,y) from rfl) l
  have R:=pair16 (show flipped v 2=(1-d,1-b) from rfl)
    (show flipped v 1=(1-y,1-x) from rfl) r
  rw [flip_score,score_swap,refl16,refl16] at R
  obtain ⟨ha,hx,ac,xc,_,hy,_⟩:=l
  have hd : d≤1:=by linarith [r.1]
  have v0:=open_pair (show w 0=(a,c) from rfl) (show w 1=(a,d) from rfl) ha ac cd hd
  have v1:=open_pair (show flipped w 2=(1-d,1-b) from rfl)
    (show flipped w 1=(1-d,1-a) from rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [flip_score,score_swap,refl16,refl16] at v1
  have e : score v [0,2]=score w [0,2]:=rfl
  have t : T v-T w=drift16 a c y x+part x b-part a b+
      (drift16 (1-d) (1-b) (1-x) (1-y)+part (1-y) (1-c)-part (1-d) (1-c)) := by
    unfold T
    rw [L,R,e,v0,v1,refl16,refl16];ring
  have f : S v-S w=part x y-part a y+(part (1-y) (1-a)-part (1-d) (1-a)) := by
    change single (a,c)+single (x,y)+single (b,d)-(single (a,c)+single (a,d)+single (b,d))=_
    rw [part_cost hx (xc.trans cy) hy,part_cost ha (ac.trans cd) hd,refl16,refl16];ring
  have z : U w≤area base+(part a b+part b c+part c d):=braid_all ha ab bc cd hd
  have g:=full16 ha ab bc cd hd hx xb cy hy
  have delta : fold16 a b x+fold16 (1-d) (1-c) (1-y)≤U v-U w:=by
    change _≤U v at g
    linarith only [g,z]
  have eq:=profile v w p
  rw [f,t] at eq
  unfold curve at eq
  change energy w p+_≤energy v p
  unfold panelGain16
  linarith only [eq,mul_le_mul_of_nonneg_left delta (show 0≤p^3 by positivity)]
#print axioms cost16
#print axioms collapse16
end
end LimitPath
