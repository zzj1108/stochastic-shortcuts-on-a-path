import FiniteChecks
import Reentry
open Shortcuts
namespace ReturnAudit.Graph
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
def adj {n : Nat} : List (Chord n) → Fin n → Fin n → Prop
  | [] => PathAdj
  | e :: es => addEdge (adj es) e.1 e.2
def dist {n : Nat} : List (Chord n) → Fin n → Fin n → Nat
  | [] => pathDist
  | e :: es => relax (dist es) e.1 e.2

theorem exactDistance {n : Nat} (xs : List (Chord n)) :
    ExactMetric (adj xs) (dist xs) := by
  induction xs with
  | nil => exact pathExact n
  | cons e es ih => exact insertExact ih e.1 e.2

theorem actual {n : Nat} (xs : List (Chord n)) (x y : Fin n) :
    Walk (adj xs) x y (dist xs x y) ∧
      ∀ j, Walk (adj xs) x y j → dist xs x y ≤ j :=
  (exactDistance xs).shortest x y

def gain {n : Nat} (l : List (Chord n)) : Nat :=
  total (@pathDist n) - total (dist l)
def triple {n : Nat} (e f g : Chord n) : V :=
  ⟨gain [e]+gain [f]+gain [g],
   gain [f,e]+gain [g,e]+gain [g,f],gain [g,f,e]⟩

def legal {n : Nat} (e f g : Chord n) := valid e f && valid e g && valid f g
def feasible (n : Nat) (v : V) :=
  ∃ e f g : Chord n, legal e f g = true ∧ triple e f g = v

-- A common factor a is suppressed in the comparison of the seven nonempty states.
theorem state_weights {n : Nat} (e f g : Chord n) (a b : Nat) :
    a*((gain [e]+gain [f]+gain [g])*(b*b)) +
    a*((gain [f,e]+gain [g,e]+gain [g,f])*(a*b)) +
    a*(gain [g,f,e]*(a*a)) = a * ReturnAudit.score (triple e f g) a b := by
  simp only [triple, ReturnAudit.score, Nat.mul_add]

def bound (n : Nat) (L : List V) :=
  ∀ z, feasible n z → ∃ q ∈ L, dom z q

theorem liftBest {n : Nat} {L : List V} (h : bound n L) {w : V} (hw : feasible n w)
    {a b : Nat} (h1 : Best (fun z => z ∈ L) w a b) : Best (feasible n) w a b := by
  refine ⟨hw,fun z hz => ?_⟩
  obtain ⟨q,hq,h₂,h₃,h₄⟩ := h z hz
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ h₂) (Nat.mul_le_mul_right _ h₃))
    (Nat.mul_le_mul_right _ h₄)) (h1.2 q hq)

theorem liftReturn {n : Nat} {L : List V} (h : bound n L) {w v : V}
    {i j k : Nat × Nat} (hw : feasible n w) (hv : feasible n v)
    (loss : ReturnAudit.score w j.1 j.2 < ReturnAudit.score v j.1 j.2)
    (hh : Returns (fun z => z ∈ L) w i j k) :
    Returns (feasible n) w i j k := by
  obtain ⟨a,b,c,d,e,f,g,l,q,_,r⟩ := hh
  exact ⟨a,b,c,d,e,f,g,l,liftBest h hw q,fun bad =>
    Nat.not_lt_of_ge (bad.2 v hv) loss,liftBest h hw r⟩

#print axioms actual
#print axioms state_weights
#print axioms liftReturn

theorem A18 : feasible 18 ⟨896,1287,505⟩ := by
  refine ⟨(2,10),(2,15),(6,15),by decide,?_⟩
  decide +kernel
theorem B18 : feasible 18 ⟨872,1303,503⟩ := by
  refine ⟨(2,10),(2,15),(7,15),by decide,?_⟩
  decide +kernel
theorem reentry18 (h : bound 18 rows18) :
    Returns (feasible 18) ⟨896,1287,505⟩ (3,2) (3,1) (7,1) :=
  liftReturn h A18 B18 (by decide +kernel) concrete18
#print axioms A18
#print axioms B18
#print axioms reentry18

theorem A26 : feasible 26 ⟨2861,4125,1632⟩ := by
  refine ⟨(3,15),(3,22),(9,22),by decide,?_⟩
  decide +kernel
theorem B26 : feasible 26 ⟨2810,4159,1629⟩ := by
  refine ⟨(3,15),(3,22),(10,22),by decide,?_⟩
  decide +kernel
theorem reentry26 (h : bound 26 rows26) :
    Returns (feasible 26) ⟨2861,4125,1632⟩ (3,2) (3,1) (12,1) :=
  liftReturn h A26 B26 (by decide +kernel) concrete26
#print axioms A26
#print axioms B26
#print axioms reentry26

theorem A40 : feasible 40 ⟨10881,15805,6289⟩ := by
  refine ⟨(5,23),(5,34),(14,34),by decide,?_⟩
  decide +kernel
theorem B40 : feasible 40 ⟨10746,15862,6283⟩ := by
  refine ⟨(5,23),(5,34),(15,34),by decide,?_⟩
  decide +kernel
theorem reentry40 (h : bound 40 rows40) :
    Returns (feasible 40) ⟨10881,15805,6289⟩ (4,1) (19,4) (17,3) :=
  liftReturn h A40 B40 (by decide +kernel) concrete40
#print axioms A40
#print axioms B40
#print axioms reentry40
end ReturnAudit.Graph
