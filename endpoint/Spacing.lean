import Separation
import Covering
import FirstLevel
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}

open scoped Classical

def leftSeed : Ticket := ⟨1,.D,(3,1)⟩
def rightSeed : Ticket := ⟨1,.D,(5,3)⟩
theorem leftOK : leftSeed.OK 1 := by
  constructor <;> norm_num [leftSeed,rightSeed,EndPell.seed,EndPell.good,Pell.norm,Row.M]
theorem rightOK : rightSeed.OK 1 := by
  constructor <;> norm_num [leftSeed,rightSeed,EndPell.seed,EndPell.good,Pell.norm,Row.M]

theorem covered (hj : 0<J) (l : T J<(n:ℝ)) :
    ∃ m : ℕ, n<m ∧ J*(m-n)≤252*n ∧ visitsAt (K*J) m := by
  by_cases y : 20≤J
  · exact largeCover y l
  have x := (above hj l).1
  have bot : 11≤n := by have := boundNat;omega
  have g : ∃ k, n<leftSeed.sz k := ⟨n+1,(Ticket.sz_mono leftOK).id_le _⟩
  let k := Nat.find g
  have h : n<leftSeed.sz k := Nat.find_spec g
  have kp : 0<k := by
    by_contra! e
    rw [show k=0 by omega,show leftSeed.sz 0=11 by decide] at h;omega
  have pre : leftSeed.sz (k-1)≤n := not_lt.mp (Nat.find_min g (show k-1<k by omega))
  have r := (Ticket.growth leftOK (k-1)).2.2
  rw [Nat.sub_add_cancel kp] at r
  have a := close_back (Ticket.hit leftOK k) (show bound*1≤leftSeed.sz k by omega)
  have e : W (leftSeed.sz k)<K*1 := by simpa [leftSeed] using a.err.2.2.1.mpr rfl
  refine ⟨_,h,?_,(realVisit (x.trans h.le)).mpr (e.le.trans ?_)⟩
  · have b := Nat.mul_le_mul_right (leftSeed.sz k-n) (show J≤19 by omega)
    omega
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by linarith [scale.1])

def Next (c : ℝ) (n m : ℕ) := n<m ∧ visitsAt c m ∧
    ∀ i : ℕ, n < i → visitsAt c i → m ≤ i

theorem gap_law (hj : 0<J) (l : T J<(n:ℝ)) (u : visitsAt (K*J) n) :
    ∃ m : ℕ, Next (K*J) n m ∧ n≤252*J*(m-n) ∧ J*(m-n)≤252*n := by
  obtain ⟨r,h,b,v⟩ := covered hj l
  have a : ∃ i : ℕ, n < i ∧ visitsAt (K*J) i := ⟨r,h,v⟩
  have s := Nat.find_spec a
  exact ⟨Nat.find a,⟨s.1,s.2,fun _ x y => Nat.find_min' a ⟨x,y⟩⟩,
    separated hj l s.1 u s.2,(Nat.mul_le_mul_left J (Nat.sub_le_sub_right
    (Nat.find_min' a (m:=r) ⟨h,v⟩) n)).trans b⟩

#print axioms covered
#print axioms gap_law
end Ends
