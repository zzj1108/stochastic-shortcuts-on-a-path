import Sites33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

def step (X V : Site) (s : ℝ) : Site := fun i=>X i+s*V i
def delta (X Y : Site) : Site := fun i=>(Y i-X i)/2
def sec (f : Site → ℝ) (X V : Site) (s : ℝ) :=
  f (step X V s)+f (step X V (-s))-2*f X
def Cubic (f : Site → ℝ) : Prop := ∀ X V s, sec f X V s = s^2*sec f X V 1

theorem Cubic.const (k : ℝ) : Cubic (fun _=>k) := by
  intro X V s
  unfold sec;ring
theorem Cubic.add {f g} (a : Cubic f) (b : Cubic g) : Cubic (fun t=>f t+g t) := by
  intro X V s
  have u:=a X V s
  have w:=b X V s
  simp only [sec] at *
  linarith only [u,w]
theorem Cubic.mul {f} (k : ℝ) (a : Cubic f) : Cubic (fun t=>k*f t) := by
  intro X V s
  have u:=congrArg (fun d : ℝ=>k*d) (a X V s)
  simp only [sec] at *
  linarith only [u]
theorem Cubic.part (i j : Fin 4) : Cubic (fun t=>LimitPath.part (t i) (t j)) := by
  intro X V s
  simp only [sec,step,LimitPath.part,gain]
  ring
theorem cross : Cubic (fun t=>(t 1-t 0)*tollIn (t 0) (t 2) (t 3) (t 1-t 0)) := by
  intro X V s
  simp only [sec,step,tollIn]
  ring

def poly (p : Rate) (t : Site) : ℝ :=
  let a:=t 0
  let b:=t 1
  let c:=t 2
  let d:=t 3
  bill ⟨1/3+part a c,1/3+part a d,1/3+part b d,1/3+part a c+part c d,
     1/3+part a c+part c d+(b-a)*tollIn a c d (b-a),
     1/3+part b d+part a b,1/3+lineU a b c d⟩ (p 0) (p 1) (p 2)

theorem polynomial (p : Rate) : Cubic (poly p) := by
  have t:=Cubic.const (1/3)
  have s:=t.add (Cubic.part 0 2)
  have v:=t.add (Cubic.part 1 3)
  have w:=s.add (Cubic.part 2 3)
  have z:=t.add (((Cubic.part 0 1).add (Cubic.part 1 2)).add (Cubic.part 2 3))
  let x:=p 0
  let y:=p 1
  let r:=p 2
  have c:=Cubic.const ((1-x)*(1-y)*(1-r)/3)
  have e:=c.add (s.mul (x*(1-y)*(1-r)))
  have f:=e.add ((t.add (Cubic.part 0 3)).mul ((1-x)*y*(1-r)))
  have g:=f.add (v.mul ((1-x)*(1-y)*r))
  have h:=g.add (w.mul (x*y*(1-r)))
  have i:=h.add ((w.add cross).mul (x*(1-y)*r))
  have j:=i.add ((v.add (Cubic.part 0 1)).mul ((1-x)*y*r))
  exact j.add (z.mul (x*y*r))

theorem poly_eq (p : Rate) {X : Site} (h : Region X) : poly p X = cost (wire X) p := by
  unfold cost expected wire
  rw [w_formula (order16 h)]
  rfl

def bend (X Y : Site) (p : Rate) :=
  cost (wire X) p+cost (wire Y) p-2*cost (wire (midpoint X Y)) p

theorem amplify {X Y : Site} (p : Rate) (h : Tight X) (g : Tight Y) (s : ℝ)
    (e : Region (step (midpoint X Y) (delta X Y) s))
    (f : Region (step (midpoint X Y) (delta X Y) (-s))) :
    s^2*bend X Y p =
    cost (wire (step (midpoint X Y) (delta X Y) s)) p+
    cost (wire (step (midpoint X Y) (delta X Y) (-s))) p-
    2*cost (wire (midpoint X Y)) p := by
  have r:=polynomial p (midpoint X Y) (delta X Y) s
  have a : step (midpoint X Y) (delta X Y) 1=Y:=by funext i;simp only [step,midpoint,delta];ring
  have b : step (midpoint X Y) (delta X Y) (-1)=X:=by funext i;simp only [step,midpoint,delta];ring
  unfold sec at r
  rw [a,b,poly_eq p e,poly_eq p f,poly_eq p (h.mid g).region,poly_eq p g.region,
    poly_eq p h.region,add_comm (cost (wire Y) p)] at r
  exact r.symm
#print axioms polynomial
#print axioms amplify
end Split33
end
end LimitPath
