import Packed
set_option autoImplicit false
namespace Packed
namespace Fast
def line (d i : Nat) := Nat.mul (Nat.mod (Nat.div d (Nat.pow 2 (Nat.mul 600 i))) C) lanes
def col (d j : Nat) := Nat.mul (Nat.div (Nat.land d (Nat.mul lanes (Nat.mul 32767 (unitAt j)))) (unitAt j)) units
def low (x y : Nat) :=
  let z := Nat.sub (Nat.add x (Nat.mul ones 16384)) y
  Nat.sub x (Nat.land z (Nat.mul (Nat.div (Nat.land z (Nat.mul ones 16384)) 16384) 16383))
def cTwo (d i : Nat) := low (col d i) (col d (Nat.add i 1))
def rTwo (d i : Nat) := low (line d i) (line d (Nat.add i 1))
def getC (d i r : Nat) := if r == 0 then col d i else
  if r == 1 then cTwo d i else low (cTwo d i) (cTwo d (Nat.add i 2))
def getR (d i r : Nat) := if r == 0 then line d i else
  if r == 1 then rTwo d i else low (rTwo d i) (rTwo d (Nat.add i 2))
def step (l r d : Nat) (e : Edge) :=
  low d (low (Nat.add (Nat.add (getC d e.1 l) ones) (getR d e.2 r))
    (Nat.add (Nat.add (getC d e.2 r) ones) (getR d e.1 l)))
def gain (d : Nat) := Nat.div (Nat.sub 21320 (Nat.mod d 32767)) 2
def triple (a b c : Nat) := Nat.add (Nat.add a b) c
def one (l r : Nat) (e : Edge) := step l r (initial 40) e
def two (l r : Nat) (e f : Edge) := step l r (one l r e) f
def upper (l r : Nat) (e f g : Edge) : P :=
  ⟨triple (gain (one l r e)) (gain (one l r f)) (gain (one l r g)),
   triple (gain (two l r e f)) (gain (two l r e g)) (gain (two l r f g)),
   gain (step l r (two l r e f) g)⟩

end Fast
end Packed
