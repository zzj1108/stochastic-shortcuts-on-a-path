import Threshold
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Code
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}

def U (d : V → Int) (x : V) := if d x%5=0 then (0:Int) else 1
def R (d : V → Int) (x : V) : Int := if d x%5=1 then 1 else if d x%5=4 then -1 else 0
def T (d : V → Int) (x : V) : Int := if d x%5=2 then 1 else if d x%5=3 then -1 else 0
def Profile (p a b : Int) := 0≤p ∧ a+b≤p ∧ a-b≤p ∧ -a+b≤p ∧ -a-b≤p ∧ (p-a-b)%2=0
def Word (G : Graph V) (d : V → Int) :=
  ∀ x, (A G d x - 2*d x)%5=0
variable {d : V → Int}
omit [DecidableEq V] in
theorem digit (d : V → Int) (x : V) :
    (U d x=0 ∧ R d x=0 ∧ T d x=0 ∨
    U d x=1 ∧ ((R d x=1 ∨ R d x= -1) ∧ T d x=0 ∨
             R d x=0 ∧ (T d x=1 ∨ T d x= -1))) ∧
    (d x-R d x-2*T d x)%5=0 ∧ Profile (U d x) (R d x) (T d x) := by
  have c : d x%5=0 ∨ d x%5=1 ∨ d x%5=2 ∨ d x%5=3 ∨ d x%5=4 := by omega
  rcases c with h|h|h|h|h <;> simp [U,R,T,Profile,h] <;> omega

theorem lift (G : Graph V) (d : V → Int) (x : V) :
    Profile (A G (U d) x) (A G (R d) x) (A G (T d) x) ∧
    (A G d x-A G (R d) x-2*A G (T d) x)%5=0 := by
  unfold A Profile
  generalize G.vs = l
  induction l with
  | nil => simp [S]
  | cons y l ih =>
    have a := (digit d y).2
    unfold Profile at a
    simp only [S,List.map_cons,List.sum_cons] at ih ⊢
    rcases G.bit x y with e|e <;> simp only [e,Int.zero_mul,Int.one_mul] <;> omega

theorem congruent (w : Word G d) (x : V) :
    (A G (R d) x+2*A G (T d) x-2*(R d x+2*T d x))%5=0 := by
  have := w x
  have m := (lift G d x).2
  have h := (digit d x).2.1
  omega

theorem sq (x : Int) : 0≤x*x := by
  by_cases p : 0≤x
  · exact Int.mul_nonneg p p
  · have u := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -x by omega)
    rwa [Int.neg_mul_neg] at u

theorem rad {p a b : Int} (v : Profile p a b) : a*a+b*b≤p*p := by
  unfold Profile at v
  have u := Int.mul_nonneg (show 0≤p-a-b by omega) (show 0≤p+a+b by omega)
  have j := Int.mul_nonneg (show 0≤p-a+b by omega) (show 0≤p+a-b by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm p a,
    Int.mul_comm p b,Int.mul_comm a b] at u j
  omega

theorem outside {p a b : Int} (v : Profile p a b) (m : (a+2*b)%5=0) :
    0≤5*(p*p)-10*p-3*(a*a+b*b) := by
  have t := rad v
  unfold Profile at v
  by_cases h : 5≤p
  · have x := Int.mul_nonneg (show 0≤p-5 by omega) (show 0≤p by omega)
    rw [Int.sub_mul] at x
    omega
  have b0 : b= -4 ∨ b= -3 ∨ b= -2 ∨ b= -1 ∨ b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
  rcases b0 with q|q|q|q|q|q|q|q|q <;> subst b <;>
   have a0 : a= -4 ∨ a= -3 ∨ a= -2 ∨ a= -1 ∨ a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  all_goals rcases a0 with r|r|r|r|r|r|r|r|r <;> subst a <;> try omega
  all_goals have e : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
  all_goals rcases e with e|e|e|e|e <;> subst p <;> omega

def loss (G : Graph V) (d : V → Int) (x : V) : Int :=
  5*(A G (U d) x*A G (U d) x + U d x*A G (U d) x) - 10*A G (U d) x -
  3*((A G (R d) x*A G (R d) x + R d x*A G (R d) x) +
     (A G (T d) x*A G (T d) x + T d x*A G (T d) x)) + 8*U d x

theorem valid (w : Word G d) (x : V) : 0≤loss G d x := by
  have v := (lift G d x).1
  have u := rad v
  have t := sq (A G (U d) x-2)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (A G (U d) x) 2] at t
  have m := congruent w x
  unfold loss
  rcases (digit d x).1 with ⟨h,a,b⟩|⟨h,rest⟩
  · rw [a,b] at m
    have o := outside v (by omega)
    rw [h,a,b]
    omega
  unfold Profile at v
  rcases rest with ⟨a|a,b⟩|⟨a,b|b⟩ <;> rw [h,a,b] <;> omega

def wt (G : Graph V) (d : V → Int) := S G.vs (U d)
def imbal (G : Graph V) (d : V → Int) :=
  S G.vs (R d)*S G.vs (R d)+S G.vs (T d)*S G.vs (T d)
theorem account (G : Graph V) (d : V → Int) :
    S G.vs (loss G d)=5*(wt G d*wt G d)-450*wt G d-3*imbal G d := by
  have u := energy G (U d)
  have v := energy G (R d)
  have w := energy G (T d)
  have e (x : V) : U d x*U d x=U d x ∧ R d x*R d x+T d x*T d x=U d x := by
    rcases (digit d x).1 with ⟨h,a,b⟩|⟨h,⟨a|a,b⟩|⟨a,b|b⟩⟩ <;> rw [h,a,b] <;> decide
  have r := congrArg (S G.vs) (funext (fun x => (e x).2))
  rw [add] at r
  have eta : S G.vs (fun x => U d x)=S G.vs (U d) := rfl
  simp only [dot,fun x => (e x).1] at u v w
  unfold loss wt imbal
  rw [add,sub,sub,scale,scale,scale,scale,add,add,add,add,totalA]
  omega

theorem minimum (w : Word G d) (h : 0<wt G d) : 90≤wt G d := by
  have q := pos G.vs _ (valid w)
  rw [account] at q
  unfold imbal at q
  have s := sq (S G.vs (R d))
  have t := sq (S G.vs (T d))
  apply Classical.byContradiction
  intro e
  have k := Int.mul_pos h (show 0<90-wt G d by omega)
  rw [Int.mul_sub,Int.mul_comm (wt G d) 90] at k
  omega
#print axioms lift
#print axioms outside
#print axioms valid
#print axioms account
#print axioms minimum
end Code
