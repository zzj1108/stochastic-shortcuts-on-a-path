import Base16
import Orbit
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

structure Chain16 (m : D) (b v : ℝ) (xs : List ℝ) : Prop where
  net : Net m
  tail : TailFree m b
  cost : area m=area base+v
  zero : ∀ x∈xs,m x b≤0

theorem first16 (a : ℝ) : Chain16 base a 0 [a] :=
  ⟨⟨initial,fun _ _=>le_rfl⟩,free_base _,by ring,by
    intro x h
    simp only [List.mem_singleton] at h
    subst x;exact (initial.zero _).le⟩

theorem Chain16.more {v : ℝ} {xs : List ℝ} (g : Chain16 m a v xs)
    (l : 0≤a) (o : a≤b) (r : b≤1) :
    Chain16 (ins m 0 a b) b (v+part a b) (b::xs) := by
  have t:=g.net.ps
  have z:=inserted t (le_refl (0:ℝ)) a b
  refine ⟨⟨z,fun x y=>(keep ..).trans (g.net.walk x y)⟩,tail_next t g.tail o,?_,?_⟩
  · rw [join_area t g.net.reg g.tail o,g.cost,part_cost l o r];ring
  · intro x h
    rcases List.mem_cons.mp h with rfl|e
    · exact (z.zero _).le
    exact (z.tri x a b).trans (by linarith only [(keep m 0 a b x a).trans (g.zero x e),toll t a b 0])

theorem fused16 {e f : ℝ} {w : Trio} (l : 0≤a) (i : a≤b) (j : b≤c) (k : c≤d)
    (t : d≤e) (u : e≤f) (r : f≤1)
    (z : ∀ i, (w i).1∈[a,b,c,d,e,f] ∧ (w i).2∈[a,b,c,d,e,f]) :
    area base+(part a b+part b c+part c d+part d e+part e f)≤U w := by
  have g1:=(first16 a).more l i (by linarith)
  have g2:=g1.more (by linarith) j (by linarith)
  have g3:=g2.more (by linarith) k (by linarith)
  have g4:=g3.more (by linarith) t (by linarith)
  have g5:=g4.more (by linarith) u r
  have le {m : D} {v : ℝ} (g : Chain16 m f v [f,e,d,c,b,a]) : area base+v≤U w := by
    have s (x : ℝ) (h : x∈[a,b,c,d,e,f]) : m x f≤0 := by
      apply g.zero
      simp only [List.mem_cons,List.mem_singleton] at h ⊢
      tauto
    have p (i : Fin 3) : m (w i).1 (w i).2≤0:=by
      linarith only [s _ (z i).1,s _ (z i).2,g.net.ps.sym (w i).2 f,g.net.ps.tri (w i).1 f (w i).2]
    have q:=area_le g.net.reg (regular w [0,1,2] le_rfl) (c:=0)
      (fun x y=>by rw [add_zero];exact maximal _ _ g.net.ps g.net.walk (fun i _=>p i) x y)
    rw [g.cost,add_zero] at q
    exact q
  simpa only [zero_add] using le g5

def layout16 (a b c d x y : ℝ) : Trio :=
  fun i=>if i=0 then (a,c) else if i=1 then (x,y) else (b,d)

def fold16 (a b x : ℝ) := part (min a x) (max a x)+part (max a x) b-part a b
theorem refl16 (a b : ℝ) : part (1-b) (1-a)=part a b := by
  unfold part gain;ring

theorem full16 (ha : 0≤a) (ab : a≤b) (bc : b≤c) (cd : c≤d) (hd : d≤1)
    (hx : 0≤x) (xb : x≤b) (cy : c≤y) (hy : y≤1) :
    area base+(part a b+part b c+part c d)+fold16 a b x+fold16 (1-d) (1-c) (1-y)
      ≤U (layout16 a b c d x y) := by
  have m {v u : ℝ} : v=min v u ∨ v=max v u:=by
    rcases le_total v u with h|h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (max_eq_left h).symm
  have g:=fused16 (le_min ha hx) (min_le_max : min a x≤max a x) (max_le ab xb)
    bc (le_min cd cy) (min_le_max : min d y≤max d y) (max_le hd hy) (w:=layout16 a b c d x y) (by
      intro i
      have p : i=0 ∨ i=1 ∨ i=2:=by omega
      have h1:=m (v:=a) (u:=x)
      have h2:=m (v:=x) (u:=a)
      have h3:=m (v:=d) (u:=y)
      have h4:=m (v:=y) (u:=d)
      rw [min_comm,max_comm] at h2 h4
      have j1 : a∈[min a x,max a x,b,c,min d y,max d y] :=
        h1.elim (fun e=>List.mem_cons.mpr (Or.inl e))
          (fun e=>List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e))))
      have j2 : x∈[min a x,max a x,b,c,min d y,max d y] :=
        h2.elim (fun e=>List.mem_cons.mpr (Or.inl e))
          (fun e=>List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e))))
      have rr {z : ℝ} (q : z=min d y ∨ z=max d y) :
          z∈[min a x,max a x,b,c,min d y,max d y] := by
        simp only [List.mem_cons,List.mem_singleton]
        exact Or.inr (Or.inr (Or.inr (Or.inr (q.imp id Or.inl))))
      rcases p with rfl|rfl|rfl
      · exact ⟨j1,show c∈[min a x,max a x,b,c,min d y,max d y] by simp⟩
      · exact ⟨j2,rr h4⟩
      · exact ⟨show b∈[min a x,max a x,b,c,min d y,max d y] by simp,rr h3⟩)
  unfold fold16
  have p : min (1-d) (1-y)=1-max d y := by
    rcases le_total d y with h|h
    · rw [max_eq_right h,min_eq_right (by linarith)]
    · rw [max_eq_left h,min_eq_left (by linarith)]
  have q : max (1-d) (1-y)=1-min d y := by
    rcases le_total d y with h|h
    · rw [min_eq_left h,max_eq_left (by linarith)]
    · rw [min_eq_right h,max_eq_right (by linarith)]
  rw [p,q,refl16,refl16,refl16]
  linarith only [g]
#print axioms fused16
#print axioms full16
end
end LimitPath
