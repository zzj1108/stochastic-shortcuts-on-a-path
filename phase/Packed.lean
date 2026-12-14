import Std
set_option autoImplicit false
namespace Packed
abbrev Edge := Nat × Nat

def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + base * pack base n (fun i => f (i+1))

def B := 2048
def C := B^18
def row (f : Nat → Nat) := pack B 18 f
def grid (f : Nat → Nat → Nat) := pack C 18 (fun i => row (f i))
def units := row (fun _ => 1)
def lanes := pack C 18 (fun _ => 1)
def ones := lanes * units
def unitAt (j : Nat) := 2^(11*j)
def line (d i : Nat) := d / 2^(198*i) % C * lanes
def col (d j : Nat) := (d &&& (lanes * (2047 * unitAt j))) / unitAt j * units

def low (x y : Nat) :=
  let z := x + ones * 1024 - y
  x - (z &&& ((z &&& (ones*1024)) / 1024 * 1023))

def relax (d : Nat) (e : Edge) :=
  low d (low (col d e.1 + ones + line d e.2) (col d e.2 + ones + line d e.1))

def initD (n i j : Nat) := if i < n ∧ j < n then i-j+(j-i) else 0
def initial (n : Nat) := grid (initD n)
def gain (n d : Nat) := (initial n % 2047 - d % 2047) / 2
def one (n : Nat) (e : Edge) := relax (initial n) e
def two (n : Nat) (e f : Edge) := relax (one n e) f
structure P where
  s : Nat
  t : Nat
  u : Nat
  deriving DecidableEq, Repr

def profile (n : Nat) (e f g : Edge) : P :=
  ⟨gain n (one n e) + gain n (one n f) + gain n (one n g),
    gain n (two n e f) + gain n (two n e g) + gain n (two n f g),
    gain n (relax (two n e f) g)⟩
def dom (a b : P) : Bool := Nat.ble b.t a.t && Nat.ble b.s a.s && Nat.ble b.u a.u
def check (n : Nat) (L : List P) (e f g : Edge) := L.any fun a => dom a (profile n e f g)
def slice (n : Nat) (L : List P) (e : Edge) : Nat → List Edge → Bool
  | 0, _ => true
  | _+1, [] => true
  | r+1, f::fs => fs.all (check n L e f) && slice n L e r fs
def edges (n : Nat) := (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => i+1 < j)).map (fun j => (i,j)))
def part (n : Nat) (L : List P) (i j : Nat) := match (edges n).drop i with
  | [] => true
  | e::es => slice n L e 16 (es.drop (16*j))
end Packed
