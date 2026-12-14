import Std
set_option autoImplicit false
namespace Packed
abbrev Edge := Nat × Nat

def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + base * pack base n (fun i => f (i+1))

def B := 32768
def C := B^40
def row (f : Nat → Nat) := pack B 40 f
def grid (f : Nat → Nat → Nat) := pack C 40 (fun i => row (f i))
def units := row (fun _ => 1)
def lanes := pack C 40 (fun _ => 1)
def ones := lanes * units
def unitAt (j : Nat) := 2^(15*j)
def line (d i : Nat) := d / 2^(600*i) % C * lanes
def col (d j : Nat) := (d &&& (lanes * (32767 * unitAt j))) / unitAt j * units

def low (x y : Nat) :=
  let z := x + ones * 16384 - y
  x - (z &&& ((z &&& (ones*16384)) / 16384 * 16383))

def relax (d : Nat) (e : Edge) :=
  low d (low (col d e.1 + ones + line d e.2) (col d e.2 + ones + line d e.1))

def initD (n i j : Nat) := if i < n ∧ j < n then i-j+(j-i) else 0
def initial (n : Nat) := grid (initD n)
def gain (n d : Nat) := (initial n % 32767 - d % 32767) / 2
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
end Packed
