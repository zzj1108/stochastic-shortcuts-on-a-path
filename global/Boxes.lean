import Packed
set_option autoImplicit false
namespace Packed
namespace Fast
def line (d i : Nat) := Nat.mul (Nat.mod (Nat.div d (Nat.pow 2 (Nat.mul 338 i))) C) lanes
def col (d j : Nat) := Nat.mul (Nat.div (Nat.land d (Nat.mul lanes (Nat.mul 8191 (unitAt j)))) (unitAt j)) units
def low (x y : Nat) :=
  let z := Nat.sub (Nat.add x (Nat.mul ones 4096)) y
  Nat.sub x (Nat.land z (Nat.mul (Nat.div (Nat.land z (Nat.mul ones 4096)) 4096) 4095))
def getC (d i r : Nat) := if r == 0 then col d i else low (col d i) (col d (Nat.add i 1))
def getR (d i r : Nat) := if r == 0 then line d i else low (line d i) (line d (Nat.add i 1))
def step (l r d : Nat) (e : Edge) :=
  low d (low (Nat.add (Nat.add (getC d e.1 l) ones) (getR d e.2 r))
    (Nat.add (Nat.add (getC d e.2 r) ones) (getR d e.1 l)))
def gain (d : Nat) := Nat.div (Nat.sub 5850 (Nat.mod d 8191)) 2
def triple (a b c : Nat) := Nat.add (Nat.add a b) c
def one (l r : Nat) (e : Edge) := step l r (initial 26) e
def two (l r : Nat) (e f : Edge) := step l r (one l r e) f
def upper (l r : Nat) (e f g : Edge) : P :=
  ⟨triple (gain (one l r e)) (gain (one l r f)) (gain (one l r g)),
   triple (gain (two l r e f)) (gain (two l r e g)) (gain (two l r f g)),
   gain (step l r (two l r e f) g)⟩

def key (e : Edge) := Nat.add (Nat.mul 13 (Nat.div e.1 2)) (Nat.div e.2 2)
def idx (e : Edge) := Nat.add (Nat.mul (key e) 1024) (Nat.add (Nat.mul 26 e.1) e.2)
def base (k : Nat) : Edge := (Nat.mul 2 (Nat.div k 13),Nat.mul 2 (Nat.mod k 13))
def choices (i : Nat) := ((List.range 169).filter (fun j => (i≤j && j/13 < j%13)))
def test (L : List P) (l r : Nat) (e f g : Edge) := L.any fun q=>dom q (upper l r e f g)
def admiss (e : Edge) := Nat.blt (Nat.add e.1 1) e.2
def leaf (L : List P) (e f g : Edge) :=
  if admiss e && admiss f && admiss g && Nat.blt (idx e) (idx f) && Nat.blt (idx f) (idx g)
  then test L 0 0 e f g else true
def vertical (e : Edge) : List Edge := [e,(e.1,Nat.add e.2 1)]
def horizontal (e : Edge) : List Edge := [e,(Nat.add e.1 1,e.2)]
def split (s : Edge → List Edge) (check : Edge → Edge → Edge → Bool) (e f g : Edge) :=
  (s e).all fun a => (s f).all fun b => (s g).all fun c => check a b c
def medium (L : List P) (e f g : Edge) :=
  test L 0 1 e f g || split vertical (leaf L) e f g
def broad (L : List P) (e f g : Edge) :=
  test L 1 1 e f g || split horizontal (medium L) e f g
def band (L : List P) (i j : Nat) :=
  (choices j).all fun k => broad L (base i) (base j) (base k)
def sample (L : List P) (i start count : Nat) :=
  ((choices i).drop start |>.take count).all (band L i)
end Fast
end Packed
