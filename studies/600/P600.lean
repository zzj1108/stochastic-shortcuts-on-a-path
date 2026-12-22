import P599
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571
namespace S600
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
open S594
open S599 Code
variable {z' : V → Zone}
theorem common (H : Painted G z) (J : Painted G z') (r : Study568.R z=Study568.R z')
    (b : B z=B z') (i j : I) (x : V) (h : z x=.rim i) (l : z' x=.rim j) :
    43≤S G.vs (meet (W z i) (W z' j)) := by
  have u (y : V) : P z i y+P z' j y-B z y ≤ meet (P z i) (P z' j) y := by
    have g := congrFun b y
    have a : 0≤B z y := by rw [evalB];cases z y <;> simp
    unfold meet
    rcases blk z i y with m|⟨m,mm⟩ <;> rcases blk z' j y with c|⟨c,cc⟩ <;> rw [m,c] <;> omega
  have a := within _ _ _ u G x
  rw [profile H i i x h,profile J j j x l,ab H,evalR] at a
  unfold F at a;rw [evalB] at a
  simp [h,Q,ind,w] at a
  have := intersect H J r i j x h l
  omega

theorem noSplit (H : Painted G z) (J : Painted G z') (r : Study568.R z=Study568.R z')
    (b : B z=B z') (i j k : I) (x y : V) (h : z x=.rim i) (l : z' x=.rim j)
    (m : z y=.rim i) (n : z' y=.rim k) : j=k := by
  by_cases q : j=k
  · exact q
  have a := common H J r b i j x h l
  have c := common H J r b i k y m n
  have u (p : V) : meet (W z i) (W z' j) p+meet (W z i) (W z' k) p≤W z i p := by
    unfold meet W ind
    split <;> split <;> split <;> first | decide | (next u v t => rw [v] at t;exact False.elim (q (Zone.rim.inj t)))
  have t := mono G.vs u
  rw [add,H.rim] at t;omega

omit [DecidableEq V] in
theorem inRim (r : Study568.R z=Study568.R z') (x : V) (i : I) (h : z x=.rim i) :
    ∃ j, z' x=.rim j := by
  have t := congrFun r x
  rw [evalR,evalR,h] at t
  cases a : z' x <;> simp [a] at t ⊢

theorem same (H : Painted G z) (J : Painted G z')
    (d : wt G (fun x => B z x-B z' x)<90) : B z=B z' := by
  let u := fun x => B z x-B z' x
  have a : Word G u := by
    intro x;unfold u;rw [minusA,ab H,ab J];omega
  have k (x : V) : 0≤U u x := by unfold U;split <;> decide
  have e : wt G u=0 := by
    have n : 0≤wt G u := pos G.vs _ k
    change wt G u<90 at d
    by_cases t : 0<wt G u
    · have := minimum a t;omega
    · omega
  funext x
  have m := vanish G.vs _ k e x (G.all x)
  unfold U u at m
  split at m
  · next h => rw [evalB,evalB] at h ⊢;cases f : z x <;> cases g : z' x <;> simp [f,g] at h ⊢
  · omega

theorem rigid (H : Painted G z) (J : Painted G z') (r : Study568.R z=Study568.R z')
    (b : B z=B z') (i : I) : ∃ j, W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨x,h⟩ : ∃ x, z x=.rim i := by
    apply Classical.byContradiction;intro a
    have t : W z i=fun _ => 0 := funext (fun x => if_neg (fun h => a ⟨x,h⟩))
    have m := H.rim i;rw [t,fixed,Int.mul_zero] at m;omega
  obtain ⟨j,l⟩ := inRim r x i h
  have eq : W z i=W z' j := by
    funext y
    have p : z y=.rim i ↔ z' y=.rim j := by
      constructor
      · intro e; obtain ⟨k,f⟩ := inRim r y i e
        rw [noSplit H J r b i j k x y h l e f];exact f
      · intro e; obtain ⟨k,f⟩ := inRim r.symm y j e
        rw [noSplit J H r.symm b.symm j i k x y l h e f];exact f
    simp only [W,ind,p]
  refine ⟨j,eq,?_⟩
  funext y
  have c := parts z y;have d := parts z' y
  have a := rimEq H y;have k := rimEq J y
  have t := H.rule i y;have u := J.rule j y
  rw [eq] at t
  unfold F at c d;rw [b,r] at c;rw [r] at a
  omega

theorem from536 (H : FromRim.LocalData G z) (J : FromRim.LocalData G z')
    (h : 536≤M G z) (j : 536≤M G z') (r : Study568.R z=Study568.R z')
    (d : wt G (fun x => B z x-B z' x)<90) :
    B z=B z' ∧ ∀ i, ∃ k, W z i=W z' k ∧ P z i=P z' k := by
  have s := S593.restore (FromRim.build H) h
  have t := S593.restore (FromRim.build J) j
  have q := same s t d
  exact ⟨q,rigid s t r q⟩
#print axioms common
#print axioms noSplit
#print axioms same
#print axioms rigid
#print axioms from536
end S600
