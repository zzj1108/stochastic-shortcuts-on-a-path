import P582
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Code
namespace S583
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {d : V → Int}

def H (d : V → Int) (x : V) := T d x * T d x
def mass (G : Graph V) (d : V → Int) := S G.vs (H d)

theorem info (G : Graph V) (d : V → Int) (x : V) :
    let p := A G (U d) x
    let k := A G (H d) x
    let a := A G (R d) x
    let b := A G (T d) x
    0≤k ∧ k≤p ∧ -k≤b ∧ b≤k ∧ k-p≤a ∧ a≤p-k ∧ (k-b)%2=0 := by
  dsimp only [A]
  generalize G.vs = l
  induction l with
  | nil => simp [S]
  | cons y l ih =>
    simp only [S,List.map_cons,List.sum_cons] at ih ⊢
    rcases G.bit x y with t|t
    · simp only [t,Int.zero_mul,Int.zero_add];exact ih
    simp only [t,Int.one_mul]
    rw [show H d y=T d y*T d y by rfl]
    rcases (digit d y).1 with ⟨q,a,b⟩|⟨q,⟨a|a,b⟩|⟨a,b|b⟩⟩ <;>
      rw [q,a,b] <;> omega

theorem localCap (w : Word G d) (x : V) :
    6*A G (H d) x - 2*(A G (H d) x*A G (U d) x + U d x*A G (H d) x) ≤
    2*(U d x-H d x) + A G (H d) x*A G (H d) x - A G (T d) x*A G (T d) x := by
  have r := info G d x
  dsimp only at r
  have m := congruent w x
  have v := (lift G d x).1
  unfold Profile at v
  let k := A G (H d) x
  have l := Int.mul_nonneg (show 0≤k-A G (T d) x by unfold k;omega)
    (show 0≤k+A G (T d) x by unfold k;omega)
  unfold k at l
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm (A G (T d) x) (A G (H d) x)] at l
  by_cases a : 3≤A G (U d) x+U d x
  · have t := Int.mul_nonneg r.1 (show 0≤A G (U d) x+U d x-3 by omega)
    rw [Int.mul_sub,Int.mul_add,Int.mul_comm (A G (H d) x) (U d x),Int.mul_comm (A G (H d) x) 3] at t
    have h : H d x≤U d x := by
      unfold H
      rcases (digit d x).1 with ⟨u,_,b⟩|⟨u,⟨_,b⟩|⟨_,b|b⟩⟩ <;> rw [u,b] <;> decide
    omega
  have c : A G (H d) x=0 ∨ A G (H d) x=1 ∨ A G (H d) x=2 := by
    have u : 0≤U d x := by unfold U;split <;> decide
    omega
  rcases c with h|h|h
  · have y : H d x≤U d x := by
      unfold H
      rcases (digit d x).1 with ⟨u,_,b⟩|⟨u,⟨_,b⟩|⟨_,b|b⟩⟩ <;> rw [u,b] <;> decide
    rw [h] at l ⊢;omega
  · have y : U d x=1 ∧ H d x=0 ∧ A G (U d) x=1 := by
      rw [show H d x=T d x*T d x by rfl]
      have lo : 0≤U d x := by unfold U;split <;> decide
      have b0 : A G (T d) x= -2 ∨ A G (T d) x= -1 ∨ A G (T d) x=0 ∨ A G (T d) x=1 ∨ A G (T d) x=2 := by omega
      have g0 : A G (R d) x= -1 ∨ A G (R d) x=0 ∨ A G (R d) x=1 := by omega
      rcases (digit d x).1 with ⟨u,c,b⟩|⟨u,⟨c|c,b⟩|⟨c,b|b⟩⟩ <;>
        rw [b] <;> rcases b0 with t|t|t|t|t <;> first | omega | (rcases g0 with j|j|j <;> rw [c,b,t,j] at m <;> first | (exfalso; exact absurd m (by decide)) | omega)
    rw [y.1,y.2.1,h,y.2.2];rw [h] at l;omega
  · have y : U d x=0 ∧ H d x=0 ∧ A G (U d) x=2 ∧ A G (T d) x=0 := by
      rw [show H d x=T d x*T d x by rfl]
      have lo : 0≤U d x := by unfold U;split <;> decide
      have b0 : A G (T d) x= -2 ∨ A G (T d) x= -1 ∨ A G (T d) x=0 ∨ A G (T d) x=1 ∨ A G (T d) x=2 := by omega
      have g0 : A G (R d) x= -1 ∨ A G (R d) x=0 ∨ A G (R d) x=1 := by omega
      rcases (digit d x).1 with ⟨u,c,b⟩|⟨u,⟨c|c,b⟩|⟨c,b|b⟩⟩ <;>
        rw [b] <;> rcases b0 with t|t|t|t|t <;> first | omega | (rcases g0 with j|j|j <;> rw [c,b,t,j] at m <;> first | (exfalso; exact absurd m (by decide)) | omega)
    rw [y.1,y.2.1,h,y.2.2.1,y.2.2.2];decide

theorem crossWalk (G : Graph V) (a b : V → Int) :
    dot G (A G a) (A G b)+dot G b (A G a) =
      56*dot G a b + S G.vs a*S G.vs b := by
  rw [pairing G (A G a) b]
  unfold dot
  rw [←add]
  have eq (x : V) : b x*A G (A G a) x+b x*A G a x =
      56*(a x*b x)+S G.vs a*b x := by
    rw [←Int.mul_add,linearWalk,Int.mul_add,Int.mul_left_comm,Int.mul_comm (b x) (a x),Int.mul_comm (b x) (S G.vs a)]
  simp only [eq,add,scale]

theorem dominance (G : Graph V) (d : V → Int) :
    dot G (T d) (A G (T d)) ≤ dot G (H d) (A G (H d)) := by
  unfold dot
  apply mono
  intro x
  have r := info G d x
  dsimp only at r
  change T d x * A G (T d) x ≤ T d x*T d x*A G (H d) x
  rcases (digit d x).1 with ⟨_,_,b⟩|⟨_,⟨_,b⟩|⟨_,b|b⟩⟩ <;> rw [b] <;> omega

theorem rare (w : Word G d) :
    232*mass G d-2*(mass G d*wt G d) + S G.vs (T d)*S G.vs (T d)
    ≤ 2*wt G d + mass G d*mass G d := by
  have p := mono G.vs (localCap w)
  simp only [sub,add,scale,totalA] at p
  have a := energy G (H d)
  have b := energy G (T d)
  have c := crossWalk G (H d) (U d)
  have h (x : V) : H d x*H d x=H d x ∧ H d x*U d x=H d x := by
    unfold H
    rcases (digit d x).1 with ⟨u,_,v⟩|⟨u,⟨_,v⟩|⟨u',v|v⟩⟩ <;> rw [v,u] <;> decide
  have j : dot G (H d) (H d)=mass G d := congrArg (S G.vs) (funext (fun x => (h x).1))
  have l : dot G (H d) (U d)=mass G d := congrArg (S G.vs) (funext (fun x => (h x).2))
  have t : dot G (T d) (T d)=mass G d := rfl
  rw [j] at a
  rw [l] at c
  rw [t] at b
  have u := dominance G d
  unfold dot at a b c u
  unfold mass wt at *
  omega

#print axioms localCap
#print axioms rare
end S583
