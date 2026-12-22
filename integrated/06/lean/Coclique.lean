import Walk
set_option autoImplicit false
namespace Coclique
open Paths Study561
variable {V : Type} [DecidableEq V] {G : Graph V} {f : V → Int}
structure Free (G : Graph V) (f : V → Int) : Prop where
  bit : ∀ x, f x=0 ∨ f x=1
  edge : ∀ x y, f x=1 → f y=1 → G.a x y=0

theorem nonneg (a b : Int) (h : a=b ∨ a=b+1) : 0≤a*b := by
  by_cases hb : 0≤b
  · exact Int.mul_nonneg (by omega) hb
  · have t := Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -b by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at t;exact t

omit [DecidableEq V] in
theorem pin (l : List V) (x : V) (hx : x ∈ l) (w : V → Int)
    (h : ∀ y, 0≤w y) (z : S l w=0) : w x=0 := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    have b := mono t (f:=fun _ => 0) (g:=w) h
    rw [fixed,Int.mul_zero] at b
    change w y+S t w=0 at z
    have := h y
    rcases List.mem_cons.mp hx with e|e
    · rw [e];omega
    · exact ih e (by omega)

theorem vanishes (h : Free G f) (x : V) (hx : f x=1) : A G f x=0 := by
  have b (y : V) : G.a x y * f y=0 := by
    rcases h.bit y with e|e
    · rw [e,Int.mul_zero]
    · rw [h.edge x y hx e,Int.zero_mul]
  simp only [A,b,fixed,Int.mul_zero]

theorem moment (h : Free G f) :
    dot G (A G f) (A G f)=56 * S G.vs f + S G.vs f*S G.vs f := by
  have a (x : V) : f x * f x=f x := by rcases h.bit x with q|q <;> simp [q]
  have b (x : V) : f x * A G f x=0 := by
    rcases h.bit x with q|q
    · rw [q,Int.zero_mul]
    · rw [vanishes h x q,Int.mul_zero]
  have m := energy G f
  simp only [dot,a,b,fixed,Int.mul_zero,Int.add_zero] at m
  exact m

def err (G : Graph V) (f : V → Int) (x : V) :=
  (A G f x-8+8*f x)*(A G f x-8+8*f x)

theorem variance (h : Free G f) :
    S G.vs (err G f)=(S G.vs f-400)*(S G.vs f-520) := by
  have l (x : V) : err G f x = A G f x * A G f x - 16*A G f x + 64 - 64*f x := by
    unfold err
    rcases h.bit x with e|e
    · rw [e,Int.mul_zero,Int.add_zero]
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (A G f x) 8]
      omega
    · rw [vanishes h x e,e];decide
  have m := moment h
  unfold dot at m
  change S G.vs (fun x => err G f x) = _
  simp only [l,sub,add,scale,fixed,G.size,totalA,m]
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (S G.vs f) 520]
  omega

theorem exclude401 (h : Free G f) (s : S G.vs f=401) : False := by
  have b := mono G.vs (f:=fun _ => 0) (g:=err G f)
    (fun _ => nonneg _ _ (Or.inl rfl))
  rw [fixed,Int.mul_zero,variance h,s] at b
  omega

theorem equitable (h : Free G f) (s : S G.vs f=400) (x : V) :
    A G f x=8-8*f x := by
  have z := variance h
  rw [s] at z
  have t := pin G.vs x (G.all x) (err G f)
    (fun _ => nonneg _ _ (Or.inl rfl)) (by rw [z];decide)
  unfold err at t
  rcases Int.mul_eq_zero.mp t with p|p <;> omega

#print axioms variance
#print axioms exclude401
#print axioms equitable
end Coclique
