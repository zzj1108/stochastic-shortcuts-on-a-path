import Std
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace T907

abbrev Pt := Fin 8 × Fin 7
def zero : Pt := (0,0)
def flip (i j : Fin 8) : Fin 8 := ⟨(i.val ^^^ j.val)%8,by omega⟩
def inc (i j : Fin 8) (t : Fin 7) : Fin 7 :=
  if i≤j then t else ⟨(8-t.val)%7,by omega⟩
def move (c x : Pt) : Pt :=
  let j := flip x.1 c.1
  (j,x.2+inc x.1 j c.2)
def owner (x y : Pt) : Pt :=
  (flip x.1 y.1, inc x.1 y.1 (y.2-x.2))

def run (c x : Pt) : Nat → Pt
  | 0 => x
  | n+1 => move c (run c x n)

def period (c : Pt) := if c.1=0 then 7 else 14

theorem recover : ∀ a : Fin 8, ∀ b : Fin 7, ∀ i : Fin 8, ∀ j : Fin 7,
    owner (i,j) (move (a,b) (i,j))=(a,b) := by decide +kernel

theorem read : ∀ i : Fin 8, ∀ j : Fin 7, ∀ k : Fin 8, ∀ l : Fin 7,
    move (owner (i,j) (k,l)) (i,j)=(k,l) := by decide +kernel

theorem noLoop : ∀ a : Fin 8, ∀ b : Fin 7, ∀ i : Fin 8, ∀ j : Fin 7,
    (a,b) ≠ zero → move (a,b) (i,j)≠(i,j) := by decide +kernel

theorem lap : ∀ a : Fin 8, ∀ b : Fin 7, ∀ i : Fin 8, ∀ j : Fin 7,
    run (a,b) (i,j) (period (a,b))=(i,j) := by decide +kernel

theorem noTwo : ∀ a : Fin 8, ∀ b : Fin 7, ∀ i : Fin 8, ∀ j : Fin 7,
    (a,b) ≠ zero → run (a,b) (i,j) 2≠(i,j) := by decide +kernel

theorem seventh : ∀ a : Fin 8, ∀ b : Fin 7, ∀ i : Fin 8, ∀ j : Fin 7,
    a≠0 → run (a,b) (i,j) 7≠(i,j) := by decide +kernel


theorem invert (c x y : Pt) (h : move c x=move c y) : x=y := by
  have a : ∀ n, run c x (n+1)=run c y (n+1) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact congrArg (move c) ih
  have b : run c x (period c)=run c y (period c) := by
    unfold period
    split
    · exact a 6
    · exact a 13
  rw [lap c.1 c.2 x.1 x.2,lap c.1 c.2 y.1 y.2] at b
  exact b

theorem cover (x y : Pt) (h : x≠y) :
    owner x y≠zero ∧ move (owner x y) x=y ∧ ∀ d, move d x=y → owner x y=d := by
  have step := read x.1 x.2 y.1 y.2
  change move (owner x y) x=y at step
  refine ⟨?_,step,?_⟩
  · intro u
    rw [u] at step
    have z : ∀ i : Fin 8, ∀ j : Fin 7, move zero (i,j)=(i,j) := by decide +kernel
    exact h ((z x.1 x.2).symm.trans step)
  · intro d w
    rw [← w]
    exact recover d.1 d.2 x.1 x.2

-- A least return time divides every return time.
theorem divides (c x : Pt) (d : Nat) (p : 0<d) (back : run c x d=x)
    (least : ∀ n, 0<n → n<d → run c x n≠x) :
    ∀ n, run c x n=x → d ∣ n := by
  have shift : ∀ n, run c x (d+n)=run c x n := by
    intro n
    induction n with
    | zero => exact back
    | succ n ih => exact congrArg (move c) ih
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases w : d≤n
    · have a := shift (n-d)
      rw [Nat.add_sub_of_le w,h] at a
      have b := ih (n-d) (by omega) a.symm
      simpa only [Nat.add_sub_of_le w] using Nat.dvd_add (Nat.dvd_refl d) b
    · by_cases m : n=0
      · subst n; exact Nat.dvd_zero _
      · exact False.elim (least n (by omega) (by omega) h)

theorem actual (c x : Pt) (h : c≠zero) (d : Nat) (p : 0<d) (back : run c x d=x)
    (least : ∀ n, 0<n → n<d → run c x n≠x) : d=period c := by
  have w := divides c x d p back least (period c) (lap c.1 c.2 x.1 x.2)
  have one : d≠1 := by intro e; subst d; exact noLoop c.1 c.2 x.1 x.2 h back
  have two : d≠2 := by intro e; subst d; exact noTwo c.1 c.2 x.1 x.2 h back
  unfold period at *
  split at w
  next u =>
    rw [if_pos u]
    have e : ∀ i : Fin 8, i.val ∣ 7 → i.val=1 ∨ i.val=7 := by decide +kernel
    have z := Nat.le_of_dvd (by decide : 0<7) w
    exact (e ⟨d,by omega⟩ w).resolve_left one
  next u =>
    rw [if_neg u]
    have e : ∀ i : Fin 15, i.val ∣ 14 → i.val=1 ∨ i.val=2 ∨ i.val=7 ∨ i.val=14 :=
      by decide +kernel
    have z := Nat.le_of_dvd (by decide : 0<14) w
    have se : d≠7 := by intro i; subst d; exact seventh c.1 c.2 x.1 x.2 u back
    exact (((e ⟨d,by omega⟩ w).resolve_left one).resolve_left two).resolve_left se

theorem evenSign (c : Pt) : (56-56/period c)%2=0 := by
  unfold period
  split <;> decide

end T907

#print axioms T907.recover
#print axioms T907.read
#print axioms T907.noLoop
#print axioms T907.lap
#print axioms T907.noTwo
#print axioms T907.seventh
#print axioms T907.invert
#print axioms T907.cover
#print axioms T907.divides
#print axioms T907.actual
#print axioms T907.evenSign
