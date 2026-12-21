import Std
namespace Study374

theorem step (k r p s : Nat) (a : 9≤k) (b : r≤30*k-88)
    (c : r+1≤(k-3)*p+3+k) (d : s+p+1=r) : s≤30*(k-1)-88 := by
  by_cases g : 29≤p
  · omega
  · have h := Nat.mul_le_mul_left (k-4) (by omega : p≤28)
    rw [show k-3=k-4+1 by omega, Nat.add_mul, Nat.one_mul] at c
    omega

inductive Chain : Nat → Nat → Nat → Prop where
| done (r : Nat) : Chain 0 r 0
| next {n r p s a t : Nat} (proj : r+1≤(n+6)*p+3+(n+9))
   (loss : s+p+1=r) (inc : a≤s) (tail : Chain n s t) : Chain (n+1) r (a+t)

def cost : Nat → Nat
| 0 => 0
| n+1 => (30*(n+8)-88)+cost n

theorem induct {n r t : Nat} (h : Chain n r t) (b : r≤30*(n+8)-88) :
    t≤cost n := by
  induction h with
  | done => exact Nat.le_refl _
  | @next n r p s a t h1 h2 h3 _ ih =>
    have g := step (n+9) r p s (by omega) b h1 h2
    exact Nat.add_le_add (Nat.le_trans h3 g) (ih g)

theorem rank (t d l : Nat) (h : Chain 47 1562 t)
    (bound : d≤1617+1562+t) (dim : d+l=89376) : 46623≤l := by
  have g := induct h (by decide)
  rw [show cost 47=39574 by decide] at g
  omega

-- audit
#print axioms step
#print axioms induct
#print axioms rank
end Study374
