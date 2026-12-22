import Coclique
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Near
open Paths Study561 Coclique
variable {V : Type} [DecidableEq V] {G : Graph V} {f d : V → Int}

theorem up (G : Graph V) {v w : V → Int} (p : ∀ x, v x ≤ w x) (x : V) :
    A G v x ≤ A G w x := by
  apply mono
  intro y
  rcases G.bit x y with e | e <;> simp [e,p y]

theorem spike (G : Graph V) (v : V → Int) (p : ∀ y, 0 ≤ v y) (x : V) :
    v x ≤ S G.vs v := by
  have t := mono G.vs (f:=fun y => if x=y then v y else 0) (g:=v)
    (fun y => by change (if x=y then v y else 0) ≤ v y; split <;> simp [p y])
  rwa [point G.vs x v G.nodup, if_pos (G.all x)] at t

theorem term (G : Graph V) (v : V → Int) (p : ∀ y, 0 ≤ v y) (x y : V) :
    G.a x y * v y ≤ A G v x :=
  spike G (fun z => G.a x z*v z) (fun z => by
    rcases G.bit x z with e | e <;> simp [e,p z]) y

theorem adjacent (G : Graph V) (x : V) : A G (G.a x) x=57 := by
  have e (z : V) : G.a x z * G.a x z=G.a x z := by
    rcases G.bit x z with a|a <;> simp [a]
  simp only [A,e,G.deg]

theorem pos (r : ∀ x, A G d x=1+7*d x)
    (m : S G.vs d=65) (b : dot G d d≤121) : ∀ x, 0≤d x := by
  let w := fun x => max (0:Int) (-d x)
  have nn (y : V) : 0≤w y := by unfold w; omega
  have h (y : V) : 2*w y ≤ d y*d y-d y := by
    have a := nonneg (d y) (d y-1) (Or.inr (by omega))
    have c := nonneg (d y+1) (d y) (Or.inr rfl)
    rw [Int.mul_sub, Int.mul_one] at a
    rw [Int.add_mul, Int.one_mul] at c
    unfold w
    omega
  have q := mono G.vs h
  rw [scale, sub, m] at q
  unfold dot at b
  have cap : S G.vs w≤28 := by omega
  intro x
  apply Classical.byContradiction
  intro neg
  have a : 1≤w x := by unfold w; omega
  have negA (y : V) : 7*w y - 1 ≤ A G w y := by
    have lower := up G (v:=fun z => (-1)*d z) (w:=w)
      (fun z => by change (-1)*d z ≤ max 0 (-d z);omega) y
    rw [timesA,r] at lower
    have z := up G (v:=fun _ => 0) (w:=w) nn y
    have zz : A G (fun _ => 0) y=0 := by simp [A,fixed]
    rw [zz] at z
    unfold w at *
    omega
  have atx := negA x
  have small : A G w x≤S G.vs w := by
    apply mono
    intro z
    rcases G.bit x z with e | e <;> simp [e,nn z]
  have cases : w x=1 ∨ w x=2 ∨ w x=3 ∨ w x=4 := by omega
  have lower (y : V) : w x * G.a x y + (6-w x)*w y ≤ A G w y := by
    have t := term G w nn y x
    rw [G.sym y x] at t
    have n := nn y
    have l := negA y
    rcases G.bit x y with e | e <;> rcases cases with c|c|c|c <;>
      rw [e,c] <;> rw [e,c] at t <;> omega
  have v := up G lower x
  rw [plusA,timesA,timesA,adjacent] at v
  have j := linearWalk G w x
  rcases cases with c|c|c|c <;> rw [c] at v <;> omega

def Shape (G : Graph V) (d : V → Int) (x : V) :=
  ∀ y, d y = (if x=y then 8 else 0) + G.a x y

theorem peak (r : ∀ x, A G d x=1+7*d x)
    (m : S G.vs d=65) (b : dot G d d≤121) (k : dot G d d ≠ 65) :
    ∃ x, Shape G d x := by
  have nn := pos r m b
  have e : ∃ x, 2≤d x := by
    apply Classical.byContradiction
    intro h
    have t (y : V) : d y*d y=d y := by
      have too : ¬2≤d y := fun u => h ⟨y,u⟩
      have := nn y
      have v : d y=0 ∨ d y=1 := by omega
      rcases v with s|s <;> simp [s]
    exact k (by simp only [dot,t,m])
  obtain ⟨x,hx⟩ := e
  have cover (y : V) : G.a x y ≤ d y := by
    have t := term G d nn y x
    rw [r,G.sym y x] at t
    rcases G.bit x y with s|s
    · rw [s];exact nn y
    · rw [s,Int.one_mul] at t
      rw [s];omega
  have u := up G cover x
  rw [adjacent,r] at u
  let v := fun y => (if x=y then (8:Int) else 0) + G.a x y
  have q : S G.vs v=65 := by
    unfold v
    rw [add,point G.vs x (fun _ => 8) G.nodup,if_pos (G.all x),G.deg]
    decide
  have dom (y : V) : 0≤d y-v y := by
    unfold v
    split
    · next a => subst y;rw [G.loop];omega
    · have := cover y;omega
  refine ⟨x,fun y => ?_⟩
  exact Int.sub_eq_zero.mp (pin G.vs y (G.all y) _ dom (by rw [sub,m,q];decide))

#print axioms peak

def dev (G : Graph V) (f : V → Int) (y : V) := A G f y-8+8*f y

theorem constant (G : Graph V) (b : Int) (x : V) :
    A G (fun _ => b) x=b*57 := by
  unfold A
  simp only [Int.mul_comm _ b,scale,G.deg]

theorem recur (G : Graph V) (f : V → Int) (x : V) :
    A G (dev G f) x=(S G.vs f-400)+7*dev G f x := by
  have h := linearWalk G f x
  unfold dev
  rw [plusA,minusA,constant,timesA]
  omega

theorem total (G : Graph V) (f : V → Int) :
    S G.vs (dev G f) = 65*(S G.vs f-400) := by
  unfold dev
  rw [add,sub,scale,fixed,G.size,totalA]
  omega

theorem extension399 (h : Free G f) (s : S G.vs f=399) :
    ∃ x, (f x=0 ∧ A G f x=0) ∧ ∀ y, f y=0 → A G f y=0 → y=x := by
  let d := fun x => (-1)*dev G f x
  have r (x : V) : A G d x=1+7*d x := by
    unfold d
    rw [timesA,recur,s];omega
  have m : S G.vs d = 65 := by
    unfold d
    rw [scale,total,s];decide
  have q : dot G d d=121 := by
    have u (x : V) : d x*d x=err G f x := by
      unfold d dev err
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul_neg]
    simp only [dot,u,variance h,s]
    decide
  obtain ⟨x,hx⟩ := peak r m (by omega) (by omega)
  have a := hx x
  rw [if_pos rfl,G.loop] at a
  unfold d dev at a
  have b : f x=0 := by
    rcases h.bit x with z|z
    · exact z
    · have := vanishes h x z;omega
  refine ⟨x,⟨b,by omega⟩,?_⟩
  intro y fy ay
  have t := hx y
  unfold d dev at t
  by_cases e : x=y
  · exact e.symm
  rw [if_neg e] at t
  have := G.bit x y; omega

theorem norm401 (G : Graph V) (f : V → Int) (p : ∀ x, f x=0 ∨ f x=1)
    (s : S G.vs f=401) :
    dot G (dev G f) (dev G f)=15*dot G f (A G f)-119 := by
  have l (x : V) : dev G f x * dev G f x =
      A G f x * A G f x - 16*A G f x + 64 - 64*f x + 16*(f x*A G f x) := by
    unfold dev
    rcases p x with e|e
    · rw [e,Int.mul_zero,Int.add_zero]
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (A G f x) 8,Int.zero_mul]
      omega
    · rw [e,Int.mul_one,Int.sub_add_cancel,Int.one_mul];omega
  have u (x : V) : f x * f x=f x := by rcases p x with q|q <;> simp [q]
  have m := energy G f
  simp only [dot,u,s] at m
  simp only [dot,l,sub,add,scale,fixed,G.size,totalA,s]
  omega

theorem lower401 (G : Graph V) (f : V → Int) (p : ∀ x, f x=0 ∨ f x=1)
    (s : S G.vs f=401) :
    16≤dot G f (A G f) ∧ (dot G f (A G f)=16 →
    ∃ x, f x=1 ∧ A G f x=8 ∧ ∀ y z, f y=1 → f z=1 → G.a y z=1 → y=x ∨ z=x) := by
  by_cases e : 16<dot G f (A G f)
  · exact ⟨by omega,fun q => False.elim (by omega)⟩
  have r (x : V) : A G (dev G f) x=1+7*dev G f x := by rw [recur,s];omega
  have m : S G.vs (dev G f)=65 := by rw [total,s];decide
  have q := norm401 G f p s
  obtain ⟨x,hx⟩ := peak r m (by omega) (by omega)
  let v := fun y => (if x=y then (64:Int) else 0) + G.a x y
  have u (y : V) : dev G f y*dev G f y=v y := by
    unfold v
    rw [hx y]
    split
    · next z => subst y;rw [G.loop];decide
    · rcases G.bit x y with a|a <;> rw [a] <;> decide
  have norm : dot G (dev G f) (dev G f)=121 := by
    simp only [dot,u,v,add,point G.vs x (fun _ => 64) G.nodup,if_pos (G.all x),G.deg]
    decide
  have onEdge (y z : V) (a : f y=1) (b : f z=1) (w : G.a y z=1) :
      y=x ∨ G.a x y=1 := by
    have n := term G f (fun t => by have := p t;omega) y z
    have j := hx y
    unfold dev at j
    by_cases c : x=y
    · exact Or.inl c.symm
    rw [if_neg c] at j
    rw [w,b] at n
    have := G.bit x y;omega
  have star (y z : V) (a : f y=1) (b : f z=1) (w : G.a y z=1) : y=x ∨ z=x := by
    rcases onEdge y z a b w with i|i
    · exact Or.inl i
    rcases onEdge z y b a (by rw [G.sym];exact w) with j|j
    · exact Or.inr j
    have a1 : x≠z := by intro t;subst z;rw [G.loop] at j;omega
    have h := G.walk x z
    rw [if_neg a1,j] at h
    have low := spike G (fun t => G.a x t*G.a t z)
      (fun t => by rcases G.bit x t with k|k <;> rcases G.bit t z with l|l <;> simp [k,l]) y
    rw [i,w] at low
    omega
  have fx : f x=1 := by
    apply Classical.byContradiction
    intro xn
    have zero (y : V) : f y * A G f y=0 := by
      rcases p y with a|a
      · rw [a,Int.zero_mul]
      have zz (z : V) : G.a y z*f z=0 := by
        rcases p z with b|b
        · rw [b,Int.mul_zero]
        rcases G.bit y z with w|w
        · rw [w,Int.zero_mul]
        rcases star y z a b w with t|t
        · exact False.elim (xn (t ▸ a))
        · exact False.elim (xn (t ▸ b))
      simp only [A,zz,fixed,Int.mul_zero]
    have z : dot G f (A G f)=0 := by simp only [dot,zero,fixed,Int.mul_zero]
    omega
  have i := hx x
  rw [if_pos rfl,G.loop] at i
  unfold dev at i
  exact ⟨by omega,fun _ => ⟨x,fx,by omega,star⟩⟩

#print axioms extension399
#print axioms lower401
end Near
