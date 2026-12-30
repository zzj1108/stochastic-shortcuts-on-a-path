import Std
/- Study 857. Natural-number operators. The grid equations and K margins
   are hypotheses. No assumptions on the number of Petersen copies. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace S857
variable {V : Type}
def tot (l : List V) (f : V → Nat) := (l.map f).sum
def op (l : List V) (H : V → V → Nat) (f : V → Nat) (x : V) :=
  tot l (fun y => H x y * f y)
def bit (n : Nat) := if n = 0 then 0 else 1
theorem bit_spec (n : Nat) : bit n ≤ 1 ∧ (bit n = 0 ↔ n = 0) := by
  unfold bit; split <;> omega
theorem tcons (x : V) (l : List V) (f : V → Nat) :
    tot (x::l) f = f x + tot l f := by simp [tot]
theorem tconst (l : List V) (n : Nat) : tot l (fun _ => n) = l.length*n := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tcons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem tadd (l : List V) (f g : V → Nat) :
    tot l (fun y => f y + g y) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tcons,tcons a l f,tcons a l g,ih]; omega
theorem tscale (l : List V) (n : Nat) (f : V → Nat) :
    tot l (fun y => n*f y) = n * tot l f := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tcons,tcons a l f,ih,Nat.mul_add]
theorem tle (l : List V) {f g : V → Nat} (h : ∀ x, f x ≤ g x) : tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [tcons,tcons a l g]; exact Nat.add_le_add (h a) ih
theorem teq (l : List V) {f g : V → Nat} (h : ∀ x, f x = g x) : tot l f = tot l g := by
  rw [funext h]
theorem singled (l : List V) (f g : V → Nat) (h : ∀ y, f y ≤ g y)
    {x : V} (hx : x ∈ l) : tot l f + g x ≤ tot l g + f x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [tcons,tcons a l g]
    rcases List.mem_cons.mp hx with rfl | hin
    · have := tle l h; omega
    · have := ih hin; have := h a; omega
theorem swap (l m : List V) (f : V → V → Nat) :
    tot l (fun x => tot m (f x)) = tot m (fun y => tot l (fun x => f x y)) := by
  induction l with
  | nil => change 0 = tot m (fun _ => 0); rw [tconst,Nat.mul_zero]
  | cons a l ih => simp only [tcons,ih,tadd]
theorem adjoint (l : List V) (H : V → V → Nat) (sym : ∀ x y, H x y = H y x)
    (f g : V → Nat) :
    tot l (fun x => f x * op l H g x) = tot l (fun x => g x * op l H f x) := by
  unfold op
  simp only [← tscale]
  rw [swap l l (fun x y => f x * (H x y * g y))]
  apply teq
  intro x; apply teq; intro y
  rw [sym y x]
  ac_rfl
theorem evenSum (l : List V) (M : V → V → Nat)
    (sym : ∀ x y, M x y = M y x) (diag : ∀ x, M x x = 0) :
    tot l (fun x => tot l (M x)) % 2 = 0 := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    have h : tot l (fun x => M x a) = tot l (M a) := teq l (fun x => sym x a)
    simp only [tcons,tadd,h,diag]
    omega
theorem ole (l : List V) (H : V → V → Nat) {f g : V → Nat} (x : V)
    (h : ∀ y, H x y = 1 → f y ≤ g y) (bin : ∀ y, H x y ≤ 1) :
    op l H f x ≤ op l H g x := by
  apply tle; intro y
  rcases Nat.eq_zero_or_pos (H x y) with he|he
  · simp [he]
  · have eq : H x y = 1 := by have := bin y; omega
    simpa [eq] using h y eq
theorem oconstant (l : List V) (H : V → V → Nat) (x : V) (n : Nat) :
    op l H (fun _ => n) x = n * tot l (H x) := by
  rw [← tscale]; exact teq l (fun y => Nat.mul_comm _ _)
theorem osingle (l : List V) (H : V → V → Nat) (x y : V) (hy : y ∈ l)
    (edge : H x y = 1) (f : V → Nat) (low : ∀ z, H x z = 1 → 1 ≤ f z)
    (bin : ∀ z, H x z ≤ 1) :
    tot l (H x) + f y ≤ op l H f x + 1 := by
  have a : ∀ z, H x z ≤ H x z * f z := by
    intro z
    by_cases hz : H x z = 1
    · simpa [hz] using low z hz
    · have h0 : H x z = 0 := by have := bin z; omega
      simp [h0]
  have u := singled l (H x) (fun z => H x z * f z) a hy
  unfold op; simpa [edge] using u

-- R and B include the cell itself. A is the internal grid adjacency.
structure Grid (V : Type) where
  cells : List V
  all : ∀ x, x ∈ cells
  size : cells.length = 3136
  H : V → V → Nat
  R : V → V → Nat
  B : V → V → Nat
  sym : ∀ x y, H x y = H y x
  binary : ∀ x y, H x y ≤ 1
  deg : ∀ x, tot cells (H x) = 55
  row : ∀ x, tot cells (R x) = 56
  col : ∀ x, tot cells (B x) = 56
  rself : ∀ x, R x x = 1
  bself : ∀ x, B x x = 1
  rb : ∀ x y, R x y ≤ 1
  bb : ∀ x y, B x y ≤ 1
  same : ∀ (f : V → Nat) x y, R x y = 1 → op cells R f x = op cells R f y
  ra : ∀ (f : V → Nat) x, op cells R (op cells H f) x + op cells R f x = tot cells f
  ba : ∀ (f : V → Nat) x, op cells B (op cells H f) x + op cells B f x = tot cells f
  ar : ∀ (f : V → Nat) x, op cells H (op cells R f) x + op cells R f x = tot cells f
  projection : ∀ (f : V → Nat) x w,
    op cells H (fun y => bit (op cells B f y)) w ≤ op cells R (fun y => bit (op cells B f y)) x
  square : ∀ (f : V → Nat) x,
    op cells H (op cells H f) x + op cells H f x + op cells R f x + op cells B f x =
      56*f x + tot cells f

namespace Grid
variable (G : Grid V)
abbrev A := op G.cells G.H
abbrev r := op G.cells G.R
abbrev c := op G.cells G.B
abbrev mass := tot G.cells

theorem totalA (f : V → Nat) : G.mass (G.A f) = 55 * G.mass f := by
  have h := adjoint G.cells G.H G.sym (fun _ => 1) f
  simp only [oconstant,G.deg,Nat.one_mul] at h
  rw [← tscale]
  exact h.trans (teq G.cells (fun _ => Nat.mul_comm _ _))

-- A total dominating set of size at most 64 has very small line sums.
variable {f : V → Nat}
theorem margins (dom : ∀ x, 1 ≤ G.A f x) (x : V) :
    G.A f x + G.r f x + 55 ≤ G.mass f ∧ G.A f x + G.c f x + 55 ≤ G.mass f := by
  have a := osingle G.cells G.R x x (G.all x) (G.rself x) (G.A f) (fun z _ => dom z) (G.rb x)
  have b := osingle G.cells G.B x x (G.all x) (G.bself x) (G.A f) (fun z _ => dom z) (G.bb x)
  rw [G.row] at a; rw [G.col] at b
  have hr := G.ra f x; have hc := G.ba f x
  unfold A r c mass at *; omega
theorem outside (dom : ∀ x, 1 ≤ G.A f x) {x w : V}
    (zero : f x = 0) (edge : G.H w x = 1) :
    G.A f w + G.A f x + G.r f x + G.c f x + 54 ≤ G.mass f := by
  have a := osingle G.cells G.H x w (G.all w) ((G.sym x w).trans edge)
    (G.A f) (fun z _ => dom z) (G.binary x)
  rw [G.deg] at a
  have e := G.square f x; rw [zero] at e
  unfold A r c mass at *; omega
theorem atMostEight (binaryF : ∀ x, f x ≤ 1) (dom : ∀ x, 1 ≤ G.A f x) (small : G.mass f ≤ 64)
    (w : V) : G.A f w ≤ 8 := by
  apply Classical.byContradiction; intro no
  have m := (G.margins dom w).1
  have high : G.A f w = 9 := by omega
  have nilrow : G.r f w = 0 := by omega
  have empty : ∀ x, G.H w x = 1 → f x = 0 → G.r f x = 0 ∧ G.c f x = 0 := by
    intro x edge zero
    have := G.outside dom zero edge; have := dom x; omega
  have seven : ∀ x, G.r f x ≤ 7 := by
    intro x; apply Classical.byContradiction; intro hx
    have a : G.A f w ≤ G.A (fun y => bit (G.c f y)) w := by
      apply ole G.cells G.H w _ (G.binary w)
      intro y _
      have b := singled G.cells (fun _ => 0) (fun z => G.B y z * f z)
        (fun z => Nat.zero_le _) (G.all y)
      simp only [tconst,G.bself,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at b
      have hc := bit_spec (G.c f y)
      change f y ≤ G.c f y at b
      have := binaryF y; omega
    have b : G.r (fun y => bit (G.c f y)) x ≤ G.r f x := by
      apply ole G.cells G.R x _ (G.rb x)
      intro y h
      have he : G.r f x = G.r f y := G.same f x y h
      have := bit_spec (G.c f y)
      by_cases zero : f y = 0
      · have s := G.square f y
        have low := ole G.cells G.H (f := fun _ => 1) (g := G.A f) y
          (fun z _ => dom z) (G.binary y)
        rw [oconstant,G.deg] at low
        have := dom y
        rw [zero] at s
        unfold A r c mass at *; omega
      · omega
    have p : G.A (fun y => bit (G.c f y)) w ≤ G.r (fun y => bit (G.c f y)) x :=
      G.projection f x w
    have := (G.margins dom x).1; have := dom x; omega
  have bound : G.A (G.r f) w ≤ G.A (fun x => 7*f x) w := by
    apply ole G.cells G.H w _ (G.binary w)
    intro x edge
    by_cases he : f x = 0
    · rw [(empty x edge he).1]; omega
    · have := seven x; omega
  have scale : G.A (fun x => 7*f x) w = 7 * G.A f w := by
    unfold A op
    rw [← tscale]
    exact teq G.cells (fun y => Nat.mul_left_comm _ _ _)
  have ar' : G.A (G.r f) w + G.r f w = G.mass f := G.ar f w
  omega

def rem7 (t : Nat) := (t-1)%7
theorem moment (t : Nat) (a : 1 ≤ t) (b : t ≤ 8) : t*t + 8 + rem7 t ≤ 9*t := by
  have : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
theorem residual (l : List V) (t : V → Nat) (h : ∀ x, 1 ≤ t x) :
    (tot l t - l.length)%7 ≤ tot l (fun x => rem7 (t x)) ∧ l.length ≤ tot l t := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    rw [tcons,tcons a l (fun x => rem7 (t x)),List.length_cons]
    have := h a
    unfold rem7 at *
    omega
theorem obstruction (s z : Nat) (small : s ≤ 64)
    (h : (s+39)*s + 8*3136 + z ≤ 9*(55*s))
    (d : (55*s-3136)%7 ≤ z) : False := by
  have step := Nat.mul_le_mul_left (64-s) (show 328 ≤ 392-s by omega)
  have a := Nat.sub_add_cancel small
  have b := Nat.sub_add_cancel (show s ≤ 392 by omega)
  have c := congrArg (fun n => (64-s)*n) b
  have e := congrArg (fun n => n*s) a
  have g := congrArg (fun n => n*392) a
  have j := congrArg (fun n => n*328) a
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm _ 392,Nat.mul_comm _ 328] at c e g j h step
  have eq : s = 64 := by omega
  subst s; omega

theorem domination (binaryF : ∀ x, f x ≤ 1) (dom : ∀ x, 1 ≤ G.A f x) : 65 ≤ G.mass f := by
  apply Classical.byContradiction; intro no
  have small : G.mass f ≤ 64 := by omega
  have upper := G.atMostEight binaryF dom small
  have lo : ∀ x, (G.mass f + 39)*f x ≤ f x * G.A (G.A f) x := by
    intro x; have hv := binaryF x
    by_cases hx : f x = 0
    · simp [hx]
    have one : f x = 1 := by omega
    rw [one,Nat.one_mul,Nat.mul_one]
    have sq := G.square f x
    have m := G.margins dom x
    have := dom x
    unfold A r c mass at *; omega
  have u := tle G.cells lo
  rw [tscale,adjoint G.cells G.H G.sym f (G.A f)] at u
  have v := tle G.cells (fun x => moment (G.A f x) (dom x) (upper x))
  rw [tadd,tadd,tconst,G.size,tscale] at v
  have m := G.totalA f
  have w := (residual G.cells (G.A f) dom).1
  rw [G.size] at w
  apply obstruction (G.mass f) (G.mass (fun x => rem7 (G.A f x))) small
  · unfold A mass at *; omega
  · unfold mass at *; omega

theorem osplit (H : V → V → Nat) (l : List V) (a b c d : V → Nat)
    (x : V) (h : ∀ w, a w + b w = c w + d w) :
    op l H a x + op l H b x = op l H c x + op l H d x := by
  unfold op; rw [← tadd,← tadd]; apply teq; intro w
  rw [← Nat.mul_add,← Nat.mul_add,h]
theorem flipSum (F : V → V → Nat) :
    G.mass (fun w => G.A (F w) w) =
      G.mass (fun x => G.A (fun w => F w x) x) := by
  unfold mass A op
  rw [swap G.cells G.cells (fun w x => G.H w x * F w x)]
  apply teq; intro x; apply teq; intro w; rw [G.sym w x]
end Grid

structure Cross {V : Type} (G : Grid V) where
  K : V → V → Nat
  sym : ∀ x y, K x y = K y x
  hollow : ∀ x, K x x = 0
  deg : ∀ x, G.mass (K x) = 55
  noRow : ∀ x, G.r (K x) x = 0
  noCol : ∀ x, G.c (K x) x = 0

namespace Cross
variable {G : Grid V} (T : Cross G)
def load (w x : V) := G.A (T.K x) w
def direct (x : V) := G.A (T.K x) x
def excess (x : V) := G.A (fun w => T.load w x - 1) x
def vacant (x : V) := G.A (fun w => 1 - T.load w x) x
def support (x : V) := bit (T.vacant x)
def dist (n : Nat) := (1-n)+(n-1)
theorem routes (x : V) :
    G.A (fun w => T.load w x) x + T.direct x = 55 := by
  have a := G.square (T.K x) x
  have h := T.noRow x; have i := T.noCol x; have j := T.deg x
  unfold Grid.r at h; unfold Grid.c at i; unfold Grid.mass at j
  rw [T.hollow,h,i,j] at a
  change G.A (G.A (T.K x)) x + G.A (T.K x) x = 55
  unfold Grid.A; omega
theorem balance (x : V) : T.vacant x = T.direct x + T.excess x := by
  have a := Grid.osplit G.H G.cells (fun w => T.load w x) (fun w => 1 - T.load w x)
    (fun _ => 1) (fun w => T.load w x - 1) x (by intro w; dsimp only; omega)
  rw [oconstant,G.deg] at a
  have b := T.routes x
  unfold vacant excess Grid.A at *; omega
theorem parity (w : V) : (G.A (T.load w) w)%2 = 0 := by
  let M := fun x y => G.H w x * (G.H w y * T.K x y)
  have hs : ∀ x y, M x y = M y x := by
    intro x y; unfold M; rw [T.sym x y]; ac_rfl
  have hd : ∀ x, M x x = 0 := by intro x; simp [M,T.hollow]
  have a := evenSum G.cells M hs hd
  unfold Grid.A op load; simp only [Grid.A,op,← tscale]
  exact a
theorem oddDefect (w : V) :
    1 ≤ G.A (fun x => dist (T.load w x)) w := by
  have p := T.parity w
  have a := Grid.osplit G.H G.cells (T.load w) (fun x => 1 - T.load w x)
    (fun _ => 1) (fun x => T.load w x - 1) w (by intro x; dsimp only; omega)
  rw [oconstant,G.deg] at a
  unfold Grid.A at *
  unfold op dist at *
  simp only [Nat.mul_add,tadd] at *
  omega
theorem visible (x w : V) (edge : G.H w x = 1) (absent : T.support x = 0) :
    dist (T.load w x) = 0 := by
  have h := (bit_spec (T.vacant x)).2.mp absent
  have b := T.balance x
  have single : ∀ g : V → Nat, g w ≤ G.A g x := by
    intro g
    have d := singled G.cells (fun _ => 0) (fun z => G.H x z * g z)
      (fun _ => Nat.zero_le _) (G.all w)
    have he := (G.sym x w).trans edge
    simpa only [tconst,he,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using d
  have i : 1 - T.load w x ≤ T.vacant x := single (fun z => 1 - T.load z x)
  have j : T.load w x - 1 ≤ T.excess x := single (fun z => T.load z x - 1)
  unfold dist; omega
theorem covers (w : V) : 1 ≤ G.A T.support w := by
  apply Classical.byContradiction; intro no
  have le : G.A (fun x => dist (T.load w x)) w ≤ G.A T.support w := by
    apply ole G.cells G.H w _ (G.binary w)
    intro x edge
    have a := singled G.cells (fun _ => 0) (fun z => G.H w z * T.support z)
      (fun _ => Nat.zero_le _) (G.all x)
    simp only [tconst,edge,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at a
    change T.support x ≤ G.A T.support w at a
    rw [T.visible x w edge (by omega)]; omega
  have := T.oddDefect w; omega
theorem coverage : 65 ≤ G.mass T.support :=
  G.domination (fun x => (bit_spec (T.vacant x)).1) T.covers
theorem chargeDistinct :
    65 ≤ G.mass T.direct + G.mass (fun x => bit (T.excess x)) := by
  have a : ∀ x, T.support x ≤ T.direct x + bit (T.excess x) := by
    intro x; unfold support; rw [T.balance]
    unfold bit; split <;> split <;> omega
  have h := tle G.cells a; rw [tadd] at h
  exact Nat.le_trans T.coverage h
theorem chargeTotal : 3136 ≤ G.mass T.direct + 2 * G.mass T.excess := by
  have a := tle G.cells (f := fun _ => 1) T.oddDefect
  rw [tconst,G.size,Nat.mul_one] at a
  have b := G.flipSum (fun w x => dist (T.load w x))
  have c : ∀ x, G.A (fun w => dist (T.load w x)) x =
      T.direct x + 2 * T.excess x := by
    intro x
    have e : G.A (fun w => dist (T.load w x)) x = T.vacant x + T.excess x := by
      unfold dist vacant excess Grid.A op
      simp only [Nat.mul_add,tadd] at *
    rw [e,T.balance]; omega
  have z := teq G.cells c; rw [tadd,tscale] at z
  exact Nat.le_trans a (Nat.le_of_eq (b.trans z))
end Cross

structure Record (V : Type) where
  G : Grid V
  T : Cross G

namespace Record
def hits (a : Record V) := a.G.mass a.T.direct
def repeated (a : Record V) := a.G.mass (fun x => bit (a.T.excess x))
def extra (a : Record V) := a.G.mass a.T.excess
theorem globalBounds (l : List (Record V)) (P : Nat)
    (edges : l.length = 92625) (copies : tot l hits = 60*P) :
    6020625 ≤ 60*P + tot l repeated ∧
    145236000 ≤ 30*P + tot l extra := by
  have i := tle l (f := fun _ => 65) (g := fun a => hits a + repeated a)
    (fun a => a.T.chargeDistinct)
  have j := tle l (f := fun _ => 3136) (g := fun a => hits a + 2*extra a)
    (fun a => a.T.chargeTotal)
  rw [tconst,edges,tadd,copies] at i
  rw [tconst,edges,tadd,copies,tscale] at j
  omega
end Record
 
-- Five balanced readings. Each ordered test selects a column whose
-- shifted pair of values cannot be attained by any different column.
namespace Panels
abbrev X := Fin 56
abbrev D := Fin 7
abbrev I := Fin 5
def b (t x : Nat) : Nat :=
  if x/7 < 6 then (x%7 + x/7*t)%7 else (x%7*(1+t) + (x/7-5)*t*t)%7
def witness (t u d e : Nat) : Nat := match t,u with
  | 0,1 => ([0, 35, 28, 21, 14, 7, 0, 0, 47, 35, 28, 21, 14, 7, 7, 0, 47, 35, 28, 21, 14, 14, 7, 0, 47, 35, 28, 21, 23, 16, 9, 2, 47, 37, 30, 29, 22, 15, 8, 1, 47, 36, 35, 28, 21, 14, 7, 0, 53] : List Nat)[7*d+e]?.getD 0
  | 0,2 => ([0, 14, 35, 7, 28, 0, 21, 21, 46, 14, 35, 7, 28, 0, 1, 22, 46, 15, 36, 8, 29, 28, 0, 21, 46, 14, 35, 7, 8, 29, 1, 22, 46, 15, 36, 35, 7, 28, 0, 21, 51, 14, 14, 35, 7, 28, 0, 21, 46] : List Nat)[7*d+e]?.getD 0
  | 0,3 => ([0, 8, 22, 36, 1, 15, 29, 28, 45, 7, 21, 35, 0, 14, 14, 28, 45, 7, 21, 35, 0, 1, 15, 29, 45, 8, 22, 36, 35, 0, 14, 28, 49, 7, 21, 21, 35, 0, 14, 28, 45, 7, 7, 21, 35, 0, 14, 28, 45] : List Nat)[7*d+e]?.getD 0
  | 0,4 => ([0, 28, 14, 0, 35, 21, 7, 7, 44, 28, 14, 0, 35, 21, 22, 8, 44, 29, 15, 1, 36, 35, 21, 7, 54, 28, 14, 0, 0, 35, 21, 7, 44, 28, 14, 15, 1, 36, 22, 8, 44, 29, 28, 14, 0, 35, 21, 7, 44] : List Nat)[7*d+e]?.getD 0
  | 1,2 => ([0, 35, 28, 21, 15, 7, 1, 0, 45, 35, 28, 21, 14, 8, 7, 1, 49, 36, 28, 21, 14, 14, 7, 0, 45, 35, 29, 21, 22, 14, 7, 0, 45, 36, 28, 29, 21, 15, 7, 0, 45, 35, 35, 28, 22, 14, 8, 0, 45] : List Nat)[7*d+e]?.getD 0
  | 1,3 => ([1, 14, 36, 7, 28, 0, 21, 21, 44, 14, 35, 7, 29, 0, 0, 22, 44, 14, 35, 7, 28, 28, 0, 21, 44, 15, 35, 7, 8, 28, 0, 21, 44, 14, 35, 35, 7, 28, 1, 21, 44, 14, 14, 35, 7, 28, 0, 21, 44] : List Nat)[7*d+e]?.getD 0
  | 1,4 => ([0, 8, 22, 35, 0, 14, 28, 28, 43, 7, 21, 35, 1, 15, 14, 28, 43, 8, 21, 35, 0, 1, 14, 28, 43, 7, 21, 36, 35, 0, 14, 29, 43, 7, 21, 22, 36, 0, 14, 28, 52, 7, 7, 21, 35, 0, 15, 29, 43] : List Nat)[7*d+e]?.getD 0
  | 2,3 => ([0, 36, 28, 21, 14, 7, 1, 0, 43, 35, 28, 22, 14, 8, 7, 0, 43, 35, 29, 21, 14, 15, 7, 1, 52, 35, 28, 21, 22, 14, 7, 0, 43, 36, 28, 28, 21, 14, 8, 0, 43, 35, 35, 29, 21, 15, 7, 0, 43] : List Nat)[7*d+e]?.getD 0
  | 2,4 => ([1, 15, 35, 7, 28, 0, 21, 21, 42, 14, 36, 7, 28, 0, 0, 21, 42, 14, 35, 8, 28, 29, 0, 21, 42, 14, 35, 7, 7, 28, 1, 21, 42, 14, 35, 35, 7, 28, 0, 22, 42, 14, 14, 35, 7, 28, 0, 21, 42] : List Nat)[7*d+e]?.getD 0
  | 3,4 => ([0, 35, 29, 21, 14, 7, 1, 0, 48, 35, 28, 21, 15, 7, 8, 0, 55, 35, 29, 21, 14, 14, 7, 0, 48, 35, 28, 22, 21, 14, 8, 0, 48, 36, 28, 28, 22, 14, 7, 1, 48, 35, 36, 28, 21, 15, 7, 0, 48] : List Nat)[7*d+e]?.getD 0
  | _,_ => 0
def failAt (t u d e : Nat) (y : X) : Bool :=
  let x := witness t u d e
  (y.val == x) || (b t y.val != (b t x + d)%7) || (b u y.val != (b u x + e)%7)
def test (t u : Nat) : Bool :=
  (List.finRange 7).all (fun d => (List.finRange 7).all (fun e =>
    decide (witness t u d.val e.val < 56) &&
      (List.finRange 56).all (failAt t u d.val e.val)))
set_option maxRecDepth 5000
set_option maxHeartbeats 90000000
theorem allTests : ∀ t u : I, t < u → test t.val u.val = true := by decide +kernel
theorem balanced : ∀ t : I, ∀ d : D,
    ((List.finRange 56).filter (fun x => b t.val x.val == d.val)).length = 8 := by decide +kernel
def eqn (t : Nat) (x y : X) := if b t x.val = b t y.val then 1 else 0
def agree (x y : X) : Nat :=
  eqn 0 x y + eqn 1 x y + eqn 2 x y + eqn 3 x y + eqn 4 x y
theorem apart : ∀ x y : X, x ≠ y → agree x y ≤ 2 := by decide +kernel
theorem memD : ∀ d : D, d ∈ List.finRange 7 := by decide +kernel
theorem memX : ∀ x : X, x ∈ List.finRange 56 := by decide +kernel
def Pure (P : X → X) (t : I) :=
  ∃ d : D, ∀ x : X, b t.val (P x).val = (b t.val x.val + d.val)%7
theorem cannot (P : X → X) (free : ∀ x, P x ≠ x) (t u : I) (lt : t < u)
    (pt : Pure P t) (pu : Pure P u) : False := by
  obtain ⟨d,hd⟩ := pt
  obtain ⟨e,he⟩ := pu
  have z := allTests t u lt
  unfold test at z
  have v := List.all_eq_true.mp (List.all_eq_true.mp z d (memD d)) e (memD e)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  let x : X := ⟨_,v.1⟩
  have h := List.all_eq_true.mp v.2 (P x) (memX _)
  unfold failAt at h
  change (( (P x).val == x.val) || (b t.val (P x).val != (b t.val x.val + d.val)%7) ||
    (b u.val (P x).val != (b u.val x.val + e.val)%7)) = true at h
  simp only [hd x,he x,bne_self_eq_false,Bool.or_false,beq_iff_eq] at h
  exact free x (Fin.eq_of_val_eq h)
theorem onlyOne (P : X → X) (free : ∀ x, P x ≠ x) {t u : I}
    (a : Pure P t) (b' : Pure P u) : t = u := by
  apply Classical.byContradiction; intro ne
  rcases Fin.lt_or_lt_of_ne ne with h | h
  · exact cannot P free t u h a b'
  · exact cannot P free u t h b' a
def choose3 (t u : I) : I × I × I := match t.val,u.val with
  | 0,0 => (1,2,3)
  | 0,1 => (2,3,4)
  | 0,2 => (1,3,4)
  | 0,3 => (1,2,4)
  | 0,4 => (1,2,3)
  | 1,0 => (2,3,4)
  | 1,1 => (0,2,3)
  | 1,2 => (0,3,4)
  | 1,3 => (0,2,4)
  | 1,4 => (0,2,3)
  | 2,0 => (1,3,4)
  | 2,1 => (0,3,4)
  | 2,2 => (0,1,3)
  | 2,3 => (0,1,4)
  | 2,4 => (0,1,3)
  | 3,0 => (1,2,4)
  | 3,1 => (0,2,4)
  | 3,2 => (0,1,4)
  | 3,3 => (0,1,2)
  | 3,4 => (0,1,2)
  | 4,0 => (1,2,3)
  | 4,1 => (0,2,3)
  | 4,2 => (0,1,3)
  | 4,3 => (0,1,2)
  | 4,4 => (0,1,2)
  | _,_ => (0,1,2)
theorem common (P Q : X → X) (p : ∀ x, P x ≠ x) (q : ∀ x, Q x ≠ x) :
    ∃ i j k : I, i<j ∧ j<k ∧
    (¬Pure P i ∧ ¬Pure Q i) ∧ (¬Pure P j ∧ ¬Pure Q j) ∧ (¬Pure P k ∧ ¬Pure Q k) := by
  have cover : ∀ F : X → X, (∀ x, F x ≠ x) → ∃ t : I, ∀ u, Pure F u → t = u := by
    intro F h
    by_cases ex : ∃ t, Pure F t
    · obtain ⟨t,ht⟩ := ex
      exact ⟨t,fun u hu => onlyOne F h ht hu⟩
    · exact ⟨0,fun u hu => False.elim (ex ⟨u,hu⟩)⟩
  obtain ⟨t,h⟩ := cover P p
  obtain ⟨u,g⟩ := cover Q q
  have finite : ∀ a b : I, let (i,j,k) := choose3 a b
      i<j ∧ j<k ∧
      (a≠i ∧ b≠i) ∧ (a≠j ∧ b≠j) ∧ (a≠k ∧ b≠k) := by decide +kernel
  obtain ⟨i,j,k,he⟩ : ∃ i j k, choose3 t u = (i,j,k) := by
    exact ⟨(choose3 t u).1,(choose3 t u).2.1,(choose3 t u).2.2,rfl⟩
  have z := finite t u
  rw [he] at z
  obtain ⟨h1,h2,a,b',c⟩ := z
  have both : ∀ v, (t≠v ∧ u≠v) → (¬Pure P v ∧ ¬Pure Q v) :=
    fun v hv => ⟨fun z => hv.1 (h v z),fun z => hv.2 (g v z)⟩
  exact ⟨i,j,k,h1,h2,both i a,both j b',both k c⟩
def vote (t : Nat) (x y z : X) := if b t x.val = b t y.val then 0 else eqn t x z
def votes (x y z : X) :=
  vote 0 x y z + vote 1 x y z + vote 2 x y z + vote 3 x y z + vote 4 x y z
theorem hit (x y z : X) (ne : x ≠ y) : 3 ≤ votes x y z ↔ z = x := by
  constructor
  · intro h
    apply Classical.byContradiction; intro no
    have a := apart x z (Ne.symm no)
    have v : ∀ t, vote t x y z ≤ eqn t x z := by
      intro t; unfold vote; split <;> omega
    have := v 0; have := v 1; have := v 2; have := v 3; have := v 4
    unfold votes agree at *; omega
  · intro h; subst z
    have a := apart x y ne
    have v : ∀ t, vote t x y x + eqn t x y = 1 := by
      intro t; by_cases he : b t x.val = b t y.val <;> simp [vote,eqn,he]
    have := v 0; have := v 1; have := v 2; have := v 3; have := v 4
    unfold votes agree at *; omega
end Panels
theorem oneWitness (l : List V) (g : V → Nat) (h : 0 < tot l g) :
    ∃ y, y ∈ l ∧ 0 < g y := by
  induction l with
  | nil => simp [tot] at h
  | cons a l ih =>
    rw [tcons] at h
    by_cases z : g a = 0
    · obtain ⟨y,hy,hp⟩ := ih (by omega)
      exact ⟨y,List.mem_cons_of_mem _ hy,hp⟩
    · exact ⟨a,List.mem_cons_self,by omega⟩
theorem twoWitness (l : List V) (g : V → Nat) (b : ∀ y, g y ≤ 1)
    (nd : l.Nodup) (h : 2 ≤ tot l g) :
    ∃ y z, y ∈ l ∧ z ∈ l ∧ y ≠ z ∧ 0 < g y ∧ 0 < g z := by
  induction l with
  | nil => simp [tot] at h
  | cons a l ih =>
    rw [tcons] at h
    have nl := List.nodup_cons.mp nd
    by_cases z : g a = 0
    · obtain ⟨x,y,hx,hy,ne,p,q⟩ := ih nl.2 (by omega)
      exact ⟨x,y,List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy,ne,p,q⟩
    · obtain ⟨y,hy,p⟩ := oneWitness l g (by have := b a; omega)
      have ne : a ≠ y := by intro eq; rw [eq] at nl; exact nl.1 hy
      exact ⟨a,y,List.mem_cons_self,List.mem_cons_of_mem _ hy,ne,by omega,p⟩
theorem repeatAt {G : Grid V} (T : Cross G) (nd : G.cells.Nodup)
    (bin : ∀ x y, T.K x y ≤ 1) (x : V) (h : T.excess x > 0) :
    ∃ w y z, G.H x w = 1 ∧ y ≠ z ∧ G.H w y = 1 ∧ T.K x y = 1 ∧
      G.H w z = 1 ∧ T.K x z = 1 := by
  obtain ⟨w,_,hw⟩ := oneWitness G.cells (fun w => G.H x w * (T.load w x - 1)) h
  have ew : G.H x w = 1 := by
    have := G.binary x w
    by_cases z : G.H x w = 0
    · simp [z] at hw
    · omega
  rw [ew,Nat.one_mul] at hw
  have b : ∀ v, G.H w v * T.K x v ≤ 1 := by
    intro v; simpa using Nat.mul_le_mul (G.binary w v) (bin x v)
  have low : 2 ≤ T.load w x := by omega
  obtain ⟨y,z,_,_,ne,p,q⟩ := twoWitness G.cells _ b nd low
  have good : ∀ v, 0 < G.H w v * T.K x v → G.H w v = 1 ∧ T.K x v = 1 := by
    intro v a
    have := G.binary w v; have := bin x v
    by_cases e : G.H w v = 0
    · simp [e] at a
    by_cases j : T.K x v = 0
    · simp [j] at a
    · omega
  exact ⟨w,y,z,ew,ne,(good y p).1,(good y p).2,good z q⟩

open Panels
-- P x y reads the row of y towards the row of x, starting at col x.
structure Readout {V : Type} {G : Grid V} (T : Cross G) where
  nd : G.cells.Nodup
  binary : ∀ x y, T.K x y ≤ 1
  col : V → X
  P : V → V → X → X
  free : ∀ x y, T.K x y = 1 → ∀ a, P x y a ≠ a
  square : ∀ x y, T.K x y = 1 →
    (P x y (P x y (col x)) = col x ↔ G.H x y = 1)

namespace Readout
variable {G : Grid V} {T : Cross G} (D : Readout T)
def score (x y : V) :=
  votes (D.col x) (D.P x y (D.col x)) (D.P x y (D.P x y (D.col x)))
theorem scoring {x y : V} (k : T.K x y = 1) : 3 ≤ D.score x y ↔ G.H x y = 1 :=
  (hit _ _ _ (Ne.symm (D.free x y k (D.col x)))).trans (D.square x y k)
def joint (x y z : V) (t : I) := ¬Pure (D.P x y) t ∧ ¬Pure (D.P x z) t
def outcome (x : V) : Prop :=
  (∃ y, T.K x y = 1 ∧ 3 ≤ D.score x y) ∨
  (∃ w y z, G.H x w = 1 ∧ y ≠ z ∧ G.H w y = 1 ∧ T.K x y = 1 ∧
    G.H w z = 1 ∧ T.K x z = 1 ∧ D.score x y ≤ 2 ∧ D.score x z ≤ 2 ∧
    ∃ i j k : I, i < j ∧ j < k ∧ D.joint x y z i ∧ D.joint x y z j ∧ D.joint x y z k)
theorem dichotomy (x : V) (s : T.support x = 1) : D.outcome x := by
  by_cases d : T.direct x = 0
  · right
    have a := T.balance x
    have pos : T.excess x > 0 := by
      unfold Cross.support at s
      have := bit_spec (T.vacant x); omega
    obtain ⟨w,y,z,e,h,p,q,r,t⟩ := repeatAt T D.nd D.binary x pos
    have low : ∀ v, T.K x v = 1 → D.score x v ≤ 2 := by
      intro v k
      apply Classical.byContradiction; intro no
      have adj := (D.scoring k).mp (by omega)
      have u := singled G.cells (fun _ => 0) (fun j => G.H x j * T.K x j)
        (fun _ => Nat.zero_le _) (G.all v)
      unfold Cross.direct Grid.A op at d
      simp only [tconst,adj,k,d,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at u
      omega
    exact ⟨w,y,z,e,h,p,q,r,t,low y q,low z t,
      common (D.P x y) (D.P x z) (D.free x y q) (D.free x z t)⟩
  · left
    obtain ⟨y,_,u⟩ := oneWitness G.cells (fun j => G.H x j * T.K x j) (Nat.zero_lt_of_ne_zero d)
    have := D.binary x y; have := G.binary x y
    by_cases k : T.K x y = 0
    · simp [k] at u
    by_cases h : G.H x y = 0
    · simp [h] at u
    have kp : T.K x y = 1 := by omega
    exact ⟨y,kp,(D.scoring kp).mpr (by omega)⟩
theorem everywhere (w : V) : ∃ x, G.H w x = 1 ∧ D.outcome x := by
  obtain ⟨x,_,u⟩ := oneWitness G.cells (fun x => G.H w x * T.support x) (T.covers w)
  have := (bit_spec (T.vacant x)).1
  have := G.binary w x
  unfold Cross.support at *
  by_cases h : G.H w x = 0
  · simp [h] at u
  by_cases k : bit (T.vacant x) = 0
  · simp [k] at u
  exact ⟨x,by omega,D.dichotomy x (by unfold Cross.support; omega)⟩
end Readout
end S857

#print axioms S857.bit_spec
#print axioms S857.tcons
#print axioms S857.tconst
#print axioms S857.tadd
#print axioms S857.tscale
#print axioms S857.tle
#print axioms S857.teq
#print axioms S857.singled
#print axioms S857.swap
#print axioms S857.adjoint
#print axioms S857.evenSum
#print axioms S857.ole
#print axioms S857.oconstant
#print axioms S857.osingle
#print axioms S857.Grid.totalA
#print axioms S857.Grid.margins
#print axioms S857.Grid.outside
#print axioms S857.Grid.atMostEight
#print axioms S857.Grid.moment
#print axioms S857.Grid.residual
#print axioms S857.Grid.obstruction
#print axioms S857.Grid.domination
#print axioms S857.Grid.osplit
#print axioms S857.Grid.flipSum
#print axioms S857.Cross.routes
#print axioms S857.Cross.balance
#print axioms S857.Cross.parity
#print axioms S857.Cross.oddDefect
#print axioms S857.Cross.visible
#print axioms S857.Cross.covers
#print axioms S857.Cross.coverage
#print axioms S857.Cross.chargeDistinct
#print axioms S857.Cross.chargeTotal
#print axioms S857.Record.globalBounds
#print axioms S857.Panels.allTests
#print axioms S857.Panels.balanced
#print axioms S857.Panels.apart
#print axioms S857.Panels.memD
#print axioms S857.Panels.memX
#print axioms S857.Panels.cannot
#print axioms S857.Panels.onlyOne
#print axioms S857.Panels.common
#print axioms S857.Panels.hit
#print axioms S857.oneWitness
#print axioms S857.twoWitness
#print axioms S857.repeatAt
#print axioms S857.Readout.scoring
#print axioms S857.Readout.dichotomy
#print axioms S857.Readout.everywhere
