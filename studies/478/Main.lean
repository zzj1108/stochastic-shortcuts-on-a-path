import Std
namespace Study478

def nbr (u : Nat) : List Nat :=
  if u < 12 then [(u+11)%12,(u+1)%12,12+(u+11)%12,12+(u+8)%12,12+(u+4)%12]
  else [(u+1)%12,(u+4)%12,(u+8)%12]
def expand (L : List Nat) := (L ++ L.flatMap nbr).eraseDups
def reach (u : Nat) := expand (expand (expand [u]))
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
theorem diameter : (List.range 24).all (fun i => (reach 0).contains i && (reach 12).contains i) = true := by decide
def hits (t : Nat) := [1,4,8].all (fun i => [1,4,8].contains ((t+i)%12))
def mirror (t : Nat) := [1,4,8].all (fun i => [1,4,8].contains ((t+12-i)%12))
theorem asymmetry : (List.range 12).filter hits = [0] ∧ (List.range 12).filter mirror = [] := by decide

theorem twists (a b c : Nat) (r : a<3 ∧ b<3 ∧ c<3)
    (p : a≠b ∧ a≠c ∧ b≠c) (h : a≠0 ∧ b≠1 ∧ c≠2) :
    (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) := by omega

-- audit
#print axioms diameter
#print axioms asymmetry
#print axioms twists
end Study478
