import Sum
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Ladder

def interp (a b c d x : ℤ) :=
  -(x-4)*(x-5)*(x-6)*a + 3*(x-3)*(x-5)*(x-6)*b -
  3*(x-3)*(x-4)*(x-6)*c + (x-3)*(x-4)*(x-5)*d
def Cubic (f : ℤ → ℤ) := ∀ t, 6*f t=interp (f 3) (f 4) (f 5) (f 6) t
def Linear (f : ℤ → ℤ) := ∃ a b, ∀ t, f t=a*t+b

theorem cub_zero : Cubic (fun _=>0) := by intro t;unfold interp;ring
theorem cub_add {f g : ℤ → ℤ} (p : Cubic f) (q : Cubic g) :
    Cubic (fun t=>f t+g t) := by
  intro t;rw [mul_add,p t,q t];unfold interp;ring
theorem cub_sub {f g : ℤ → ℤ} (p : Cubic f) (q : Cubic g) :
    Cubic (fun t=>f t-g t) := by
  intro t;rw [mul_sub,p t,q t];unfold interp;ring
theorem prod {f g h : ℤ → ℤ} (p : Linear f) (q : Linear g) (r : Linear h) :
    Cubic (fun t=>f t*g t*h t) := by
  obtain ⟨a,b,u⟩:=p;obtain ⟨c,d,v⟩:=q;obtain ⟨e,m,w⟩:=r
  intro t;simp only [interp,u,v,w];ring

theorem anti_cube (a b c d e f : ℤ) (l : Line) :
    Cubic (fun t => anti (a*t+b) c (d*t+e) f (l.atK t)) := by
  unfold anti Line.atK
  apply cub_add
  · apply cub_add
    · apply prod
      · exact ⟨6*a,6*b, by intro t;ring⟩
      · exact ⟨d,e,fun _=>rfl⟩
      · exact ⟨l.k,l.c,fun _=>rfl⟩
    · apply prod
      · exact ⟨3*(c*d+a*f),3*(c*e+b*f),by intro t;ring⟩
      · exact ⟨l.k,l.c,fun _=>rfl⟩
      · exact ⟨l.k,l.c-1,by intro t;ring⟩
  · apply prod
    · exact ⟨c*f*l.k,c*f*l.c,by intro t;ring⟩
    · exact ⟨l.k,l.c-1,by intro t;ring⟩
    · exact ⟨2*l.k,2*l.c-1,by intro t;ring⟩

theorem tile_cube (a b : Line) (c d : Cut) (z : Form) : Cubic (tile a b c d z) := by
  have e (k : ℤ) : 2*(z.k*k+z.c)+z.y*((c.k+d.k)*k+c.c+d.c-1)=
      (2*z.k+z.y*(c.k+d.k))*k+(2*z.c+z.y*(c.c+d.c-1)) := by ring
  change Cubic (fun k=>tile a b c d z k)
  simp only [tile,e]
  exact cub_sub (anti_cube _ _ _ _ _ _ b) (anti_cube _ _ _ _ _ _ a)
theorem stripe_cube (a b : Line) (c : Cut) (w : Strip) : Cubic (fun k=>stripe a b k c w) := by
  induction w generalizing c with
  | nil => exact cub_zero
  | cons z w ih =>
    obtain ⟨d,u⟩ := z
    exact cub_add (tile_cube a b c d u) (ih d)
theorem total_cube (a : Line) (w : Atlas) : Cubic (fun k=>total k a w) := by
  induction w generalizing a with
  | nil => exact cub_zero
  | cons z w ih =>
    obtain ⟨b,u⟩ := z
    exact cub_add (stripe_cube a b diag u) (ih b)

def bill (cap : Line) (s : Family) (k : ℤ) := 72*cost (cap.atK k) (net s k)
theorem evaluate {cap : Line} {m k : ℤ} {s : Family} {w : Atlas} {a b c d : ℤ}
    (u : atlasEnd cap m s start w=true) (p : total 3 start w=a) (q : total 4 start w=b)
    (r : total 5 start w=c) (z : total 6 start w=d) (h : m≤k) :
    bill cap s k=interp a b c d k := by
  unfold bill
  rw [show (72:ℤ)=6*12 by decide,mul_assoc,certified u h]
  exact (total_cube start w k).trans (by dsimp only;rw [p,q,r,z])
#print axioms evaluate
end Ladder
