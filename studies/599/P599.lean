import P598
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S599
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
open S594
variable {z' : V → Zone}
def meet (a b : V → Int) (x : V) := a x*b x
theorem amono (G : Graph V) {a b : V → Int} (k : ∀ y, a y≤b y) (x : V) :
    A G a x≤A G b x := by
  apply mono;intro y
  rcases G.bit x y with h|h <;> rw [h] <;> have := k y <;> omega

theorem within (a b u : V → Int) (e : ∀ y, a y+b y-u y≤meet a b y)
    (G : Graph V) (x : V) : A G a x+A G b x-A G u x≤A G (meet a b) x := by
  have k := amono G (a:=fun y => a y+b y-u y) e x
  rw [minusA,plusA] at k;exact k

omit [DecidableEq V] in
theorem rim (z : V → Zone) (i : I) (y : V) : W z i y=0 ∨ W z i y=1 ∧ R z y=1 := by
  by_cases q : z y=.rim i
  · rw [evalR];simp [W,ind,q]
  · exact Or.inl (if_neg q)
omit [DecidableEq V] in
theorem blk (z : V → Zone) (i : I) (y : V) : P z i y=0 ∨ P z i y=1 ∧ B z y=1 := by
  by_cases q : z y=.block i
  · rw [evalB];simp [P,ind,q]
  · exact Or.inl (if_neg q)

theorem intersect (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I)
    (x : V) (h : z x=.rim i) (l : z' x=.rim j) :
    3+4*A G (meet (P z i) (P z' j)) x ≤ S G.vs (meet (W z i) (W z' j)) := by
  let k := meet (W z i) (W z' j)
  let t := meet (P z i) (P z' j)
  have u (y : V) : W z i y+W z' j y-R z y ≤ k y := by
    have g := congrFun r y
    have a : 0≤R z y := by rw [evalR];cases z y <;> simp
    unfold k meet
    rcases rim z i y with b|⟨b,bb⟩ <;> rcases rim z' j y with c|⟨c,cc⟩ <;> rw [b,c] <;> omega
  have a (y : V) := within _ _ _ u G y
  have v : k x=1 := by simp [k,meet,W,ind,h,l]
  have c : 2≤A G k x := by
    have m := a x
    rw [H.rule,J.rule,rimEq H,evalR] at m
    simp [C,W,P,Q,ind,h,l] at m;exact m
  have lower (y : V) : G.a x y+4*t y ≤ A G k y := by
    have b : G.a x y ≤ A G k y := by
      have o (p : V) : (if x=p then G.a y p*k p else 0) ≤ G.a y p*k p := by
        split
        · exact Int.le_refl _
        · unfold k meet
          rcases G.bit y p with e|e <;> rcases rim z i p with f|⟨f,_⟩ <;>
            rcases rim z' j p with m|⟨m,_⟩ <;> rw [e,f,m] <;> decide
      have w := mono G.vs o
      rw [point G.vs x _ G.nodup,if_pos (G.all x),v,Int.mul_one,G.sym y x] at w;exact w
    by_cases p : z y=.block i
    · by_cases q : z' y=.block j
      · have m := a y
        rw [H.rule,J.rule,rimEq H,evalR] at m
        simp [C,W,P,Q,ind,p,q] at m
        have e : G.a x y≤1 := by have := G.bit x y;omega
        have f : t y=1 := by simp [t,meet,P,ind,p,q]
        change 5≤A G k y at m;omega
      · simpa [t,meet,P,ind,q] using b
    · simpa [t,meet,P,ind,p] using b
  have f := amono G lower x
  rw [plusA,timesA] at f
  have g : A G (G.a x) x=57 := by
    have m (y : V) : G.a x y*G.a x y=G.a x y := by rcases G.bit x y with p|p <;> rw [p] <;> decide
    unfold A;rw [funext m,G.deg]
  have o := linearWalk G k x
  change 3+4*A G t x≤S G.vs k
  omega
#print axioms intersect
end S599
