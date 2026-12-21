import Std
namespace Study446

def ev : List (List Nat) := [[1,2,0,4,5,6,7,3], [2,0,1,5,3,7,4,6], [3,4,5,6,7,0,2,1], [4,3,6,7,1,2,5,0], [5,6,7,1,2,3,0,4], [6,7,4,2,0,1,3,5], [7,5,3,0,6,4,1,2]]
def od : List (List Nat) := [[1,2,3,4,5,6,7,0], [2,0,4,1,6,7,5,3], [3,4,0,5,7,1,2,6], [4,3,6,7,1,2,0,5], [5,6,7,0,2,4,3,1], [6,7,5,2,3,0,1,4], [7,5,1,6,0,3,4,2]]
def atRow (p : List Nat) (i : Nat) := p[i]?.getD 99
def inv (p : List Nat) : Nat := ((List.range 8).map fun i =>
  ((List.range i).filter fun j => atRow p j > atRow p i).length).sum
def valid (s : List (List Nat)) (b : Nat) : Bool :=
  s.length == 7 &&
  s.all (fun p => decide (p.Perm (List.range 8)) && inv p % 2 == b &&
    (List.range 8).all (fun i => atRow p (atRow p i) != i)) &&
  (List.range 8).all (fun i => decide ((i :: s.map (fun p => atRow p i)).Perm (List.range 8)))
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
theorem certificate : valid ev 0 = true ∧ valid od 1 = true := by decide


theorem shift : ∀ h x : Fin 7, h.val≠0 → (x.val+2*h.val)%7≠x.val := by decide

-- audit
#print axioms certificate
#print axioms shift
end Study446
